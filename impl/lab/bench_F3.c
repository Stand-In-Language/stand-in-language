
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
#define CID_______Spec_Same 20
#define CID_______Spec_Drop 21
#define CID_______Spec_Both 22
#define CID_______Spec_Left 23
#define CID_______Spec_Right 24
#define CID_______Spec_Then 25
#define CID_______Spec_If 26
#define CID_______Spec_Twice 27
#define CID_______Spec_Atom 28
#define CID_______Spec_Pair 29
#define CID____Telomare_Same 30
#define CID____Telomare_Drop 31
#define CID____Telomare_Both 32
#define CID____Telomare_Left 33
#define CID____Telomare_Right 34
#define CID____Telomare_Then 35
#define CID____Telomare_If 36
#define CID____Telomare_Br 37
#define CID____Telomare_Twice 38
#define CID_WNil 39
#define CID_F3_Zap 40
#define CID_F3_Get 41
#define CID_F3_On 42
#define CID_F3_Seq 43
#define CID_F3_Dup 44
#define CID_F3_Par 45
#define CID_F3_Swp 46
#define CID_F3_KR 47
#define CID_F3_KL 48
#define CID_F3_Sel 49
#define CID_F3_Tst 50
#define CID_F3_Alt 51
#define CID_F3_Opt 52
#define CID_F3_Opn 53
#define CID_F3_Rep 54
#define CID_F3_TwW 55
#define CID_F3_TwU 56
#define CID_F3_HGet 57
#define CID_F3_HNil 58
#define CID_F3_HOn 59
#define CID_F3_HOptT 60
#define CID_F3_HOptF 61
#define CID_F3_HWhen 62
#define CID_F3_HUnls 63
#define CID_F3_HAny 64
#define CID_F3_PEnd 65
#define CID_F3_PL 66
#define CID_F3_PR 67
#define CID_F3_PRun 68
#define CID_F3_PWalk1 69
#define CID_F3_PWalk2 70
#define CID_F3_PFork 71
#define CID_LT 72
#define CID_EQ 73
#define CID_GT 74
#define CID_F3_WP 75
#define CID_F3_SL 76
#define CID_F3_SR 77
#define CID_F3_SN 78
#define CID_F3_SX 79
#define CID_IO_args 80
#define CID_IO_print 81
#define CID_IO_now 82
#define CID_IO_print_err 83
#define FID_F3_cat 0
#define FID_F3_cat_k26 1
#define FID_F3_cat_k27 2
#define FID_F3_weigh 3
#define FID_F3_weigh_k37 4
#define FID_F3_weigh_k38 5
#define FID_F3_weigh_k39 6
#define FID_F3_weigh_k40 7
#define FID_F3_weigh_k41 8
#define FID_F3_weigh_k42 9
#define FID_F3_weigh_k43 10
#define FID_F3_weigh_k44 11
#define FID_F3_weigh_k45 12
#define FID_F3_weigh_k46 13
#define FID_F3_weigh_k47 14
#define FID_F3_weigh_k48 15
#define FID_F3_weigh_k49 16
#define FID_F3_weigh_k50 17
#define FID_F3_weigh_k51 18
#define FID_F3_weigh_k52 19
#define FID_F3_weigh_k53 20
#define FID_F3_weigh_k54 21
#define FID_F3_weigh_k55 22
#define FID_F3_weigh_k56 23
#define FID_F3_weigh_k57 24
#define FID_F3_pexec 25
#define FID_F3_pexec_k60 26
#define FID_F3_pexec_k61 27
#define FID_F3_pexec_k62 28
#define FID_F3_pexec_k63 29
#define FID_F3_pexec_k64 30
#define FID_F3_pexec_k65 31
#define FID_F3_pexec_j64 32
#define FID_F3_pexec_k67 33
#define FID_F3_pexec_k68 34
#define FID_F3_pexec_k69 35
#define FID_F3_pexec_k70 36
#define FID_F3_pexec_k71 37
#define FID_F3_pexec_k72 38
#define FID_F3_pexec_k73 39
#define FID_F3_pexec_k74 40
#define FID_F3_pexec_j73 41
#define FID_F3_pexec_k76 42
#define FID_F3_pexec_k77 43
#define FID_F3_pexec_j76 44
#define FID_F3_pexec_k79 45
#define FID_F3_pexec_k80 46
#define FID_F3_pexec_k81 47
#define FID_F3_pexec_k82 48
#define FID_F3_pexec_k83 49
#define FID_F3_pexec_k84 50
#define FID_F3_pexec_k85 51
#define FID_F3_pexec_k86 52
#define FID_F3_pexec_k87 53
#define FID_F3_pexec_k88 54
#define FID_F3_pexec_j87 55
#define FID_F3_pexec_k90 56
#define FID_F3_pexec_k91 57
#define FID_F3_pexec_j90 58
#define FID_F3_pexec_k93 59
#define FID_F3_pexec_k94 60
#define FID_F3_pexec_k95 61
#define FID_F3_pexec_k96 62
#define FID_F3_pexec_k97 63
#define FID_F3_pexec_k98 64
#define FID_F3_pexec_k99 65
#define FID_F3_pexec_k100 66
#define FID_F3_pexec_k101 67
#define FID_F3_pexec_k102 68
#define FID_F3_pexec_k103 69
#define FID_F3_pexec_k104 70
#define FID_F3_pexec_k105 71
#define FID_F3_pexec_k106 72
#define FID_U32_show_go 73
#define FID_F3_exec 74
#define FID_F3_exec_k114 75
#define FID_F3_exec_k115 76
#define FID_F3_exec_k116 77
#define FID_F3_exec_k117 78
#define FID_F3_exec_k118 79
#define FID_F3_exec_k119 80
#define FID_F3_exec_k120 81
#define FID_F3_exec_k121 82
#define FID_F3_exec_k122 83
#define FID_F3_exec_k123 84
#define FID_F3_exec_k124 85
#define FID_F3_exec_k125 86
#define FID_F3_exec_k126 87
#define FID_F3_exec_k127 88
#define FID_F3_exec_k128 89
#define FID_F3_exec_k129 90
#define FID_F3_exec_k130 91
#define FID_F3_plan 92
#define FID_F3_plan_k141 93
#define FID_String_length 94
#define FID_String_length_k148 95
#define FID_Nat_read_go 96
#define FID_F3_compile 97
#define FID_F3_compile_k155 98
#define FID_F3_compile_k156 99
#define FID_F3_compile_k157 100
#define FID_F3_compile_k158 101
#define FID_F3_compile_k159 102
#define FID_F3_compile_k160 103
#define FID_F3_compile_k161 104
#define FID_F3_compile_k162 105
#define FID_F3_compile_k163 106
#define FID_F3_compile_k164 107
#define FID_F3_compile_k165 108
#define FID_F3_compile_k166 109
#define FID_F3_pgo 110
#define FID_F3_pgo_k169 111
#define FID_F3_pgo_k170 112
#define FID_Nat_read_fits 113
#define FID_Nat_read_fits_k172 114
#define FID_Nat_show_fin 115
#define FID_dig 116
#define FID_dig_k178 117
#define FID_dig_k179 118
#define FID_U32_show 119
#define FID_F3_one 120
#define FID_F3_one_k186 121
#define FID_F3_one_k187 122
#define FID_Nat_read 123
#define FID_Nat_read_k191 124
#define FID_dupt 125
#define FID_dupt_k194 126
#define FID_dupt_k195 127
#define FID_full 128
#define FID_full_k198 129
#define FID_full_k199 130
#define FID_mapt 131
#define FID_mapt_k202 132
#define FID_mapt_k203 133
#define FID_tw 134
#define FID_tw_k206 135
#define FID_Nat_show 136
#define FID_String_append 137
#define FID_String_append_k209 138
#define FID_show 139
#define FID_show_k211 140
#define FID_show_k212 141
#define FID_show_k213 142
#define FID_show_k214 143
#define FID_show_k215 144
#define FID_show_k216 145
#define FID_show_k217 146
#define FID_exec 147
#define FID_exec_k220 148
#define FID_exec_k221 149
#define FID____Telomare_of 150
#define FID____Telomare_of_k223 151
#define FID____Telomare_of_k224 152
#define FID____Telomare_of_k225 153
#define FID____Telomare_of_k226 154
#define FID____Telomare_of_k227 155
#define FID____Telomare_of_k228 156
#define FID____Telomare_of_k229 157
#define FID____Telomare_of_k230 158
#define FID_nat 159
#define FID_nat_k232 160
#define FID_job 161
#define FID_job_k234 162
#define FID_job_k235 163
#define FID_job_k236 164
#define FID_job_k237 165
#define FID_job_k238 166
#define FID_job_k239 167
#define FID_job_k240 168
#define FID_job_k241 169
#define FID_job_k242 170
#define FID_job_k243 171
#define FID_IO_bind 172
#define FID_IO_bind_c286 173
#define FID_IO_bind_k287 174
#define FID_main 175
#define FID_main_c289 176
#define FID_main_c290 177
#define FID_main_k291 178
#define FID_main_k292 179
#define FID_main_k293 180
#define FID_main_c294 181
#define FID_main_c295 182
#define FID_main_k296 183
#define FID_main_k297 184
#define FID_main_c298 185
#define FID_main_c299 186
#define FID_main_c300 187
#define FID_main_c301 188
#define FID_main_k302 189
#define FID_main_c303 190
#define FID_main_c304 191
#define FID_main_c305 192
#define FID_main_c306 193
#define FID_main_k307 194
#define FID_main_k308 195
#define FID_main_k309 196
#define FID_main_k310 197
#define FID_main_k311 198
#define FID_IO_args 199
#define FID_IO_print 200
#define FID_IO_now 201
#define FID_IO_print_err 202
#define FID_IO_emit 203
#define FID_Clo_apply 204
#define FID_EXIT 205
#define FID_ENTER 206
CONSTV Fid FID_T[] = { { 2, 0, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 3, 2, 0, 1 }, { 4, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 2, 2, 0, 1 }, { 4, 0, 0, 0 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 4, 1, 0, 0 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 4, 1, 0, 0 }, { 3, 1, 0, 1 }, { 3, 1, 0, 0 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 0, 0, 1 }, { 3, 0, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 1, 0, 0, 1 }, { 1, 1, 0, 1 }, { 2, 0, 0, 1 }, { 1, 0, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 4, 3, 0, 1 }, { 6, 3, 0, 1 }, { 3, 3, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 1, 0 }, { 3, 1, 0, 0 }, { 3, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 4, 0, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 4, 3, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 0, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 2, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 0, 0, 0 }, { 4, 3, 0, 0 }, { 4, 3, 0, 0 }, { 1, 0, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 3, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 2, 0, 1 }, { 3, 0, 0, 1 }, { 1, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 2, 1, 0, 1 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 2, 1, 0, 0 }, { 0, 0, 0, 0 }, { 1, 0, 0, 0 }, { 1, 0, 0, 0 }, { 4, 1, 0, 0 }, { 4, 1, 0, 0 }, { 3, 2, 0, 0 }, { 4, 0, 0, 0 }, { 4, 0, 0, 0 }, { 4, 1, 0, 0 }, { 2, 1, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 1, 0, 0 }, { 4, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 0 }, { 3, 0, 0, 1 }, { 3, 1, 0, 1 }, { 2, 1, 0, 1 }, { 2, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 1, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 1 }, { 1, 0, 0, 1 }, { 2, 0, 0, 0 } };
CONSTV Cid CID_T[] = { { 2, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 0, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 0, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 3, 1, 0 }, { 1, 1, 0 }, { 0, 1, 0 }, { 2, 1, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 0, 1, 0 }, { 1, 1, 0 }, { 1, 1, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 0, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 0, 0, 0 }, { 1, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 }, { 1, 0, 0 }, { 2, 0, 0 } };
#define STAT_LEN 171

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

#define WL_TABLE WL_X(FID_F3_cat) WL_X(FID_F3_cat_k26) WL_X(FID_F3_cat_k27) WL_X(FID_F3_weigh) WL_X(FID_F3_weigh_k37) WL_X(FID_F3_weigh_k38) WL_X(FID_F3_weigh_k39) WL_X(FID_F3_weigh_k40) WL_X(FID_F3_weigh_k41) WL_X(FID_F3_weigh_k42) WL_X(FID_F3_weigh_k43) WL_X(FID_F3_weigh_k44) WL_X(FID_F3_weigh_k45) WL_X(FID_F3_weigh_k46) WL_X(FID_F3_weigh_k47) WL_X(FID_F3_weigh_k48) WL_X(FID_F3_weigh_k49) WL_X(FID_F3_weigh_k50) WL_X(FID_F3_weigh_k51) WL_X(FID_F3_weigh_k52) WL_X(FID_F3_weigh_k53) WL_X(FID_F3_weigh_k54) WL_X(FID_F3_weigh_k55) WL_X(FID_F3_weigh_k56) WL_X(FID_F3_weigh_k57) WL_X(FID_F3_pexec) WL_X(FID_F3_pexec_k60) WL_X(FID_F3_pexec_k61) WL_X(FID_F3_pexec_k62) WL_X(FID_F3_pexec_k63) WL_X(FID_F3_pexec_k64) WL_X(FID_F3_pexec_k65) WL_X(FID_F3_pexec_j64) WL_X(FID_F3_pexec_k67) WL_X(FID_F3_pexec_k68) WL_X(FID_F3_pexec_k69) WL_X(FID_F3_pexec_k70) WL_X(FID_F3_pexec_k71) WL_X(FID_F3_pexec_k72) WL_X(FID_F3_pexec_k73) WL_X(FID_F3_pexec_k74) WL_X(FID_F3_pexec_j73) WL_X(FID_F3_pexec_k76) WL_X(FID_F3_pexec_k77) WL_X(FID_F3_pexec_j76) WL_X(FID_F3_pexec_k79) WL_X(FID_F3_pexec_k80) WL_X(FID_F3_pexec_k81) WL_X(FID_F3_pexec_k82) WL_X(FID_F3_pexec_k83) WL_X(FID_F3_pexec_k84) WL_X(FID_F3_pexec_k85) WL_X(FID_F3_pexec_k86) WL_X(FID_F3_pexec_k87) WL_X(FID_F3_pexec_k88) WL_X(FID_F3_pexec_j87) WL_X(FID_F3_pexec_k90) WL_X(FID_F3_pexec_k91) WL_X(FID_F3_pexec_j90) WL_X(FID_F3_pexec_k93) WL_X(FID_F3_pexec_k94) WL_X(FID_F3_pexec_k95) WL_X(FID_F3_pexec_k96) WL_X(FID_F3_pexec_k97) WL_X(FID_F3_pexec_k98) WL_X(FID_F3_pexec_k99) WL_X(FID_F3_pexec_k100) WL_X(FID_F3_pexec_k101) WL_X(FID_F3_pexec_k102) WL_X(FID_F3_pexec_k103) WL_X(FID_F3_pexec_k104) WL_X(FID_F3_pexec_k105) WL_X(FID_F3_pexec_k106) WL_X(FID_U32_show_go) WL_X(FID_F3_exec) WL_X(FID_F3_exec_k114) WL_X(FID_F3_exec_k115) WL_X(FID_F3_exec_k116) WL_X(FID_F3_exec_k117) WL_X(FID_F3_exec_k118) WL_X(FID_F3_exec_k119) WL_X(FID_F3_exec_k120) WL_X(FID_F3_exec_k121) WL_X(FID_F3_exec_k122) WL_X(FID_F3_exec_k123) WL_X(FID_F3_exec_k124) WL_X(FID_F3_exec_k125) WL_X(FID_F3_exec_k126) WL_X(FID_F3_exec_k127) WL_X(FID_F3_exec_k128) WL_X(FID_F3_exec_k129) WL_X(FID_F3_exec_k130) WL_X(FID_F3_plan) WL_X(FID_F3_plan_k141) WL_X(FID_String_length) WL_X(FID_String_length_k148) WL_X(FID_Nat_read_go) WL_X(FID_F3_compile) WL_X(FID_F3_compile_k155) WL_X(FID_F3_compile_k156) WL_X(FID_F3_compile_k157) WL_X(FID_F3_compile_k158) WL_X(FID_F3_compile_k159) WL_X(FID_F3_compile_k160) WL_X(FID_F3_compile_k161) WL_X(FID_F3_compile_k162) WL_X(FID_F3_compile_k163) WL_X(FID_F3_compile_k164) WL_X(FID_F3_compile_k165) WL_X(FID_F3_compile_k166) WL_X(FID_F3_pgo) WL_X(FID_F3_pgo_k169) WL_X(FID_F3_pgo_k170) WL_X(FID_Nat_read_fits) WL_X(FID_Nat_read_fits_k172) WL_X(FID_Nat_show_fin) WL_X(FID_dig) WL_X(FID_dig_k178) WL_X(FID_dig_k179) WL_X(FID_U32_show) WL_X(FID_F3_one) WL_X(FID_F3_one_k186) WL_X(FID_F3_one_k187) WL_X(FID_Nat_read) WL_X(FID_Nat_read_k191) WL_X(FID_dupt) WL_X(FID_dupt_k194) WL_X(FID_dupt_k195) WL_X(FID_full) WL_X(FID_full_k198) WL_X(FID_full_k199) WL_X(FID_mapt) WL_X(FID_mapt_k202) WL_X(FID_mapt_k203) WL_X(FID_tw) WL_X(FID_tw_k206) WL_X(FID_Nat_show) WL_X(FID_String_append) WL_X(FID_String_append_k209) WL_X(FID_show) WL_X(FID_show_k211) WL_X(FID_show_k212) WL_X(FID_show_k213) WL_X(FID_show_k214) WL_X(FID_show_k215) WL_X(FID_show_k216) WL_X(FID_show_k217) WL_X(FID_exec) WL_X(FID_exec_k220) WL_X(FID_exec_k221) WL_X(FID____Telomare_of) WL_X(FID____Telomare_of_k223) WL_X(FID____Telomare_of_k224) WL_X(FID____Telomare_of_k225) WL_X(FID____Telomare_of_k226) WL_X(FID____Telomare_of_k227) WL_X(FID____Telomare_of_k228) WL_X(FID____Telomare_of_k229) WL_X(FID____Telomare_of_k230) WL_X(FID_nat) WL_X(FID_nat_k232) WL_X(FID_job) WL_X(FID_job_k234) WL_X(FID_job_k235) WL_X(FID_job_k236) WL_X(FID_job_k237) WL_X(FID_job_k238) WL_X(FID_job_k239) WL_X(FID_job_k240) WL_X(FID_job_k241) WL_X(FID_job_k242) WL_X(FID_job_k243) WL_X(FID_IO_bind) WL_X(FID_IO_bind_c286) WL_X(FID_IO_bind_k287) WL_X(FID_main) WL_X(FID_main_c289) WL_X(FID_main_c290) WL_X(FID_main_k291) WL_X(FID_main_k292) WL_X(FID_main_k293) WL_X(FID_main_c294) WL_X(FID_main_c295) WL_X(FID_main_k296) WL_X(FID_main_k297) WL_X(FID_main_c298) WL_X(FID_main_c299) WL_X(FID_main_c300) WL_X(FID_main_c301) WL_X(FID_main_k302) WL_X(FID_main_c303) WL_X(FID_main_c304) WL_X(FID_main_c305) WL_X(FID_main_c306) WL_X(FID_main_k307) WL_X(FID_main_k308) WL_X(FID_main_k309) WL_X(FID_main_k310) WL_X(FID_main_k311) WL_X(FID_IO_args) WL_X(FID_IO_print) WL_X(FID_IO_now) WL_X(FID_IO_print_err) WL_X(FID_IO_emit) WL_X(FID_Clo_apply) WL_X(FID_EXIT)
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

CONSTV u64 STAT_IMG[] = { term_pak(CID_F3_PEnd, 0), term_pak(CID_F3_Zap, 0), 48ull, term_pak(CID_SNil, 0), 53ull, term_pak(CID_SNil, 0), 53ull, term_ctr(CID_SCon, STAT_OFF + 4), 54ull, term_ctr(CID_SCon, STAT_OFF + 6), 48ull, term_ctr(CID_SCon, STAT_OFF + 8), 49ull, term_ctr(CID_SCon, STAT_OFF + 10), 55ull, term_ctr(CID_SCon, STAT_OFF + 12), 54ull, term_ctr(CID_SCon, STAT_OFF + 14), 55ull, term_ctr(CID_SCon, STAT_OFF + 16), 57ull, term_ctr(CID_SCon, STAT_OFF + 18), 52ull, term_ctr(CID_SCon, STAT_OFF + 20), 55ull, term_ctr(CID_SCon, STAT_OFF + 22), 52ull, term_ctr(CID_SCon, STAT_OFF + 24), 49ull, term_ctr(CID_SCon, STAT_OFF + 26), 56ull, term_ctr(CID_SCon, STAT_OFF + 28), 50ull, term_ctr(CID_SCon, STAT_OFF + 30), term_pak(CID_______Spec_Left, 0), term_pak(CID_______Spec_Left, 0), term_pak(CID_______Spec_Right, 0), term_pak(CID_______Spec_Drop, 0), term_ctr(CID_______Spec_Then, STAT_OFF + 34), term_ctr(CID_______Spec_Both, STAT_OFF + 36), term_pak(CID_______Spec_Left, 0), term_ctr(CID_______Spec_Both, STAT_OFF + 38), term_pak(CID_______Spec_Same, 0), term_pak(CID_______Spec_Same, 0), term_pak(CID_______Spec_Drop, 0), 32ull, term_pak(CID_SNil, 0), 109ull, term_pak(CID_SNil, 0), 111ull, term_ctr(CID_SCon, STAT_OFF + 47), 116ull, term_ctr(CID_SCon, STAT_OFF + 49), 97ull, term_ctr(CID_SCon, STAT_OFF + 51), 114ull, term_pak(CID_SNil, 0), 105ull, term_ctr(CID_SCon, STAT_OFF + 55), 97ull, term_ctr(CID_SCon, STAT_OFF + 57), 112ull, term_ctr(CID_SCon, STAT_OFF + 59), term_pak(CID_______Spec_Same, 0), term_pak(CID_______Spec_Left, 0), term_pak(CID_______Spec_Same, 0), term_pak(CID_______Spec_Same, 0), term_pak(CID_______Spec_Same, 0), term_pak(CID_______Spec_Right, 0), term_pak(CID_______Spec_Left, 0), term_pak(CID_______Spec_Left, 0), term_ctr(CID_______Spec_Both, STAT_OFF + 38), term_ctr(CID_______Spec_Both, STAT_OFF + 68), 119ull, term_ctr(CID_SCon, STAT_OFF + 45), 111ull, term_ctr(CID_SCon, STAT_OFF + 73), 104ull, term_ctr(CID_SCon, STAT_OFF + 75), 115ull, term_ctr(CID_SCon, STAT_OFF + 77), 32ull, term_ctr(CID_SCon, STAT_OFF + 79), 115ull, term_ctr(CID_SCon, STAT_OFF + 45), 109ull, term_ctr(CID_SCon, STAT_OFF + 83), 62ull, term_pak(CID_SNil, 0), 109ull, term_ctr(CID_SCon, STAT_OFF + 87), 60ull, term_ctr(CID_SCon, STAT_OFF + 89), 32ull, term_ctr(CID_SCon, STAT_OFF + 91), 62ull, term_ctr(CID_SCon, STAT_OFF + 93), 107ull, term_ctr(CID_SCon, STAT_OFF + 95), 60ull, term_ctr(CID_SCon, STAT_OFF + 97), 32ull, term_ctr(CID_SCon, STAT_OFF + 99), 62ull, term_ctr(CID_SCon, STAT_OFF + 101), 101ull, term_ctr(CID_SCon, STAT_OFF + 103), 109ull, term_ctr(CID_SCon, STAT_OFF + 105), 97ull, term_ctr(CID_SCon, STAT_OFF + 107), 110ull, term_ctr(CID_SCon, STAT_OFF + 109), 60ull, term_ctr(CID_SCon, STAT_OFF + 111), 32ull, term_ctr(CID_SCon, STAT_OFF + 113), 62ull, term_ctr(CID_SCon, STAT_OFF + 115), 117ull, term_ctr(CID_SCon, STAT_OFF + 117), 112ull, term_ctr(CID_SCon, STAT_OFF + 119), 103ull, term_ctr(CID_SCon, STAT_OFF + 121), 124ull, term_ctr(CID_SCon, STAT_OFF + 123), 121ull, term_ctr(CID_SCon, STAT_OFF + 125), 110ull, term_ctr(CID_SCon, STAT_OFF + 127), 97ull, term_ctr(CID_SCon, STAT_OFF + 129), 109ull, term_ctr(CID_SCon, STAT_OFF + 131), 124ull, term_ctr(CID_SCon, STAT_OFF + 133), 101ull, term_ctr(CID_SCon, STAT_OFF + 135), 110ull, term_ctr(CID_SCon, STAT_OFF + 137), 111ull, term_ctr(CID_SCon, STAT_OFF + 139), 60ull, term_ctr(CID_SCon, STAT_OFF + 141), 32ull, term_ctr(CID_SCon, STAT_OFF + 143), 104ull, term_ctr(CID_SCon, STAT_OFF + 145), 99ull, term_ctr(CID_SCon, STAT_OFF + 147), 110ull, term_ctr(CID_SCon, STAT_OFF + 149), 101ull, term_ctr(CID_SCon, STAT_OFF + 151), 98ull, term_ctr(CID_SCon, STAT_OFF + 153), 32ull, term_ctr(CID_SCon, STAT_OFF + 155), 58ull, term_ctr(CID_SCon, STAT_OFF + 157), 101ull, term_ctr(CID_SCon, STAT_OFF + 159), 103ull, term_ctr(CID_SCon, STAT_OFF + 161), 97ull, term_ctr(CID_SCon, STAT_OFF + 163), 115ull, term_ctr(CID_SCon, STAT_OFF + 165), 117ull, term_ctr(CID_SCon, STAT_OFF + 167) };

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
    if (term_aux(_a_1) == CID_F3_PRun) {
      if (term_aux(_b_1) == CID_F3_PRun) {
        o[0] = term_pak(CID_F3_PRun, 0);
      } else {
        u64 _nd_1 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_1 + 0] = term_pak(CID_F3_PRun, 0);
        e.mem[_nd_1 + 1] = _b_1;
        o[0] = term_ctr(CID_F3_PWalk2, _nd_1);
      }
    } else {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = _a_1;
      e.mem[_nd_2 + 1] = _b_1;
      o[0] = term_ctr(CID_F3_PWalk2, _nd_2);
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
    if (term_aux(_r_0) == CID_F3_PEnd) {
      o[0] = _x_1;
    } else if (term_aux(_r_0) == CID_F3_PL) {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _r_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      u64 _nd_1 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = rfc_seal(e, _f_1);
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = term_ctr(CID_F3_PL, _nd_1);
      e.mem[_nd_2 + 1] = _x_1;
      o[0] = term_ctr(CID_F3_On, _nd_2);
    } else {
      Term _fb_2[1];
      u64 _sp_2 = ctr_take(e, _r_0, 1, _fb_2);
      Term _f_2 = _fb_2[0];
      u64 _nd_3 = _sp_2 >= HEAP_OFF ? _sp_2 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = rfc_seal(e, _f_2);
      u64 _nd_4 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_4 + 0] = term_ctr(CID_F3_PR, _nd_3);
      e.mem[_nd_4 + 1] = _x_1;
      o[0] = term_ctr(CID_F3_On, _nd_4);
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
    if (term_aux(_a_2) == CID_F3_PRun) {
      o[0] = term_pak(CID_F3_PRun, 0);
    } else if (term_aux(_a_2) == CID_F3_PWalk1) {
      u64 _sp_0 = term_loc(_a_2);
      Term _f_0 = e.mem[_sp_0 + 0];
      u64 _nd_0 = _sp_0;
      e.mem[_nd_0 + 0] = _f_0;
      u64 _nd_1 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = term_ctr(CID_F3_PWalk1, _nd_0);
      o[0] = term_ctr(CID_F3_PWalk1, _nd_1);
    } else if (term_aux(_a_2) == CID_F3_PWalk2) {
      u64 _sp_1 = term_loc(_a_2);
      Term _f_1 = e.mem[_sp_1 + 0];
      Term _f_2 = e.mem[_sp_1 + 1];
      u64 _nd_2 = _sp_1;
      e.mem[_nd_2 + 0] = _f_1;
      e.mem[_nd_2 + 1] = _f_2;
      u64 _nd_3 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = term_ctr(CID_F3_PWalk2, _nd_2);
      o[0] = term_ctr(CID_F3_PWalk1, _nd_3);
    } else {
      u64 _sp_2 = term_loc(_a_2);
      Term _f_3 = e.mem[_sp_2 + 0];
      Term _f_4 = e.mem[_sp_2 + 1];
      u64 _nd_4 = _sp_2;
      e.mem[_nd_4 + 0] = _f_3;
      e.mem[_nd_4 + 1] = _f_4;
      u64 _nd_5 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_5 + 0] = term_ctr(CID_F3_PFork, _nd_4);
      o[0] = term_ctr(CID_F3_PWalk1, _nd_5);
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
        o[0] = term_ctr(CID_F3_PFork, _nd_0);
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

INLINE Term spin_9(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_1 = r0;
  WL_SPIN
    if (term_aux(_d_1) == CID_______Spec_Atom) {
      o[0] = term_pak(CID_______Spec_Atom, 0);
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

INLINE Term spin_10(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_2 = r0;
  WL_SPIN
    if (term_aux(_d_2) == CID_______Spec_Atom) {
      o[0] = term_pak(CID_______Spec_Atom, 0);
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

INLINE Term spin_11(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  WL_SPIN
    if (term_aux(_p_0) == CID_F3_PEnd) {
      o[0] = 1;
    } else if (term_aux(_p_0) == CID_F3_PL) {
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

INLINE Term spin_12(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  WL_SPIN
    if (term_aux(_p_0) == CID_F3_PEnd) {
      o[0] = 3;
      o[1] = term_ctr(CID_F3_Get, STAT_OFF + 0);
    } else if (term_aux(_p_0) == CID_F3_PL) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _p_0, 1, _fb_0);
      Term _f_0 = _fb_0[0];
      u64 _nd_0 = _sp_0 >= HEAP_OFF ? _sp_0 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = _f_0;
      o[0] = 0;
      o[1] = term_ctr(CID_F3_Get, _nd_0);
    } else {
      Term _fb_1[1];
      u64 _sp_1 = ctr_take(e, _p_0, 1, _fb_1);
      Term _f_1 = _fb_1[0];
      u64 _nd_1 = _sp_1 >= HEAP_OFF ? _sp_1 : heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = _f_1;
      o[0] = 1;
      o[1] = term_ctr(CID_F3_Get, _nd_1);
    }
  break;
  }
  return 1;
}

INLINE Term spin_13(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_1 = r0;
  Term _x_0 = r1;
  WL_SPIN
    if (term_aux(_p_1) == CID_F3_PEnd) {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = term_pak(CID_F3_PEnd, 0);
      e.mem[_nd_2 + 1] = _x_0;
      o[0] = 3;
      o[1] = term_ctr(CID_F3_On, _nd_2);
    } else if (term_aux(_p_1) == CID_F3_PL) {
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

INLINE Term spin_14(Env e, THR Term* o) {
  u32 wpoll = 0;
  WL_SPIN
    o[0] = 1ull;
    o[1] = term_pak(CID_F3_PRun, 0);
  break;
  }
  return 1;
}

INLINE Term spin_15(Env e, THR Term* o, u32 r0, Term r1) {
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

INLINE Term spin_16(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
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

INLINE Term spin_17(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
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
    if (spin_7(e, _o_10, _a_4) == 0) {
      return 0;
    }
    _v_7 = (u32)_o_10[0];
    u32 _v_8 = 0;
    Term _o_11[1];
    if (spin_7(e, _o_11, _b_2) == 0) {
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

INLINE Term spin_18(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_6 = r0;
  Term _a_7 = r1;
  WL_SPIN
    u32 _v_9 = 0;
    Term _o_23[1];
    if (spin_4(e, _o_23, _a_6) == 0) {
      return 0;
    }
    _v_9 = (u32)_o_23[0];
    Term _v_10 = 0;
    Term _o_24[1];
    if (spin_5(e, _o_24, _a_7) == 0) {
      return 0;
    }
    _v_10 = _o_24[0];
    o[0] = _v_9;
    o[1] = _v_10;
  break;
  }
  return 1;
}

INLINE Term spin_19(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_8 = r0;
  Term _a_9 = r1;
  WL_SPIN
    term_sink(e, _a_9);
    Term _o_26[1];
    if (spin_4(e, _o_26, _a_8) == 0) {
      return 0;
    }
    o[0] = (u32)_o_26[0];
  break;
  }
  return 1;
}

INLINE Term spin_20(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  Term _d_1 = r1;
  WL_SPIN
    if (term_aux(_p_0) == CID_F3_PEnd) {
      o[0] = _d_1;
    } else if (term_aux(_p_0) == CID_F3_PL) {
      u64 _sp_1 = term_peek(e.mem, _p_0);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _v_0 = 0;
      Term _o_0[1];
      if (spin_9(e, _o_0, _d_1) == 0) {
        return 0;
      }
      _v_0 = _o_0[0];
      r0 = _f_2;
      r1 = _v_0;
      _p_0 = r0;
      _d_1 = r1;
      WL_AGAIN(spin_20);
    } else {
      u64 _sp_2 = term_peek(e.mem, _p_0);
      Term _f_3 = e.mem[_sp_2 + 0];
      Term _v_1 = 0;
      Term _o_1[1];
      if (spin_10(e, _o_1, _d_1) == 0) {
        return 0;
      }
      _v_1 = _o_1[0];
      r0 = _f_3;
      r1 = _v_1;
      _p_0 = r0;
      _d_1 = r1;
      WL_AGAIN(spin_20);
    }
  break;
  }
  return 1;
}

INLINE Term spin_21(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _p_1 = r0;
  Term _d_5 = r1;
  WL_SPIN
    if (term_aux(_p_1) == CID_F3_PEnd) {
      if (term_aux(_d_5) == CID_______Spec_Atom) {
        o[0] = 0;
      } else {
        u64 _sp_28 = term_peek(e.mem, _d_5);
        Term _f_82 = e.mem[_sp_28 + 0];
        Term _f_83 = e.mem[_sp_28 + 1];
        o[0] = 1;
      }
    } else if (term_aux(_p_1) == CID_F3_PL) {
      u64 _sp_29 = term_peek(e.mem, _p_1);
      Term _f_84 = e.mem[_sp_29 + 0];
      if (term_aux(_d_5) == CID_______Spec_Atom) {
        o[0] = 0;
      } else {
        u64 _sp_30 = term_peek(e.mem, _d_5);
        Term _f_85 = e.mem[_sp_30 + 0];
        Term _f_86 = e.mem[_sp_30 + 1];
        r0 = _f_84;
        r1 = _f_85;
        _p_1 = r0;
        _d_5 = r1;
        WL_AGAIN(spin_21);
      }
    } else {
      u64 _sp_31 = term_peek(e.mem, _p_1);
      Term _f_87 = e.mem[_sp_31 + 0];
      if (term_aux(_d_5) == CID_______Spec_Atom) {
        o[0] = 0;
      } else {
        u64 _sp_32 = term_peek(e.mem, _d_5);
        Term _f_88 = e.mem[_sp_32 + 0];
        Term _f_89 = e.mem[_sp_32 + 1];
        r0 = _f_87;
        r1 = _f_89;
        _p_1 = r0;
        _d_5 = r1;
        WL_AGAIN(spin_21);
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_22(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _d_7 = r0;
  WL_SPIN
    if (term_aux(_d_7) == CID_______Spec_Atom) {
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

INLINE Term spin_23(Env e, THR Term* o, Term r0, Term r1, u32 r2) {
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
          WL_AGAIN(spin_23);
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

INLINE Term spin_24(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _s_0 = r0;
  Term _s_1 = r1;
  Term _s_2 = r2;
  WL_SPIN
    if (_s_0 == 0) {
      Term _o_0[1];
      if (spin_11(e, _o_0, _s_1) == 0) {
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
    } else {
      o[0] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_25(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
  u32 wpoll = 0;
  u32 _s_3 = r0;
  Term _s_4 = r1;
  Term _s_5 = r2;
  WL_SPIN
    if (_s_3 == 0) {
      u64 _nd_0 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = _s_4;
      o[0] = term_ctr(CID_F3_Get, _nd_0);
    } else if (_s_3 == 1) {
      o[0] = term_pak(CID_F3_Zap, 0);
    } else if (_s_3 == 2) {
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = _s_4;
      e.mem[_nd_1 + 1] = _s_5;
      o[0] = term_ctr(CID_F3_On, _nd_1);
    } else if (_s_3 == 3) {
      u64 _nd_2 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_2 + 0] = _s_4;
      o[0] = term_ctr(CID_F3_Opt, _nd_2);
    } else if (_s_3 == 4) {
      u64 _nd_3 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_3 + 0] = _s_4;
      o[0] = term_ctr(CID_F3_Opn, _nd_3);
    } else if (_s_3 == 5) {
      u64 _nd_4 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_4 + 0] = _s_5;
      u64 _nd_5 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_5 + 0] = _s_4;
      e.mem[_nd_5 + 1] = term_ctr(CID_F3_Opt, _nd_4);
      o[0] = term_ctr(CID_F3_Sel, _nd_5);
    } else if (_s_3 == 6) {
      u64 _nd_6 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_6 + 0] = _s_5;
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = _s_4;
      e.mem[_nd_7 + 1] = term_ctr(CID_F3_Opn, _nd_6);
      o[0] = term_ctr(CID_F3_Sel, _nd_7);
    } else {
      o[0] = _s_4;
    }
  break;
  }
  return 1;
}

INLINE Term spin_26(Env e, THR Term* o, u32 r0, u32 r1, Term r2, Term r3) {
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
        u64 _nd_8 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_8 + 0] = _a_3;
        e.mem[_nd_8 + 1] = _b_3;
        o[0] = 7;
        o[1] = term_ctr(CID_F3_Alt, _nd_8);
        o[2] = 0;
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_27(Env e, THR Term* o, Term r0, u32 r1, Term r2, Term r3) {
  u32 wpoll = 0;
  Term _p_0 = r0;
  u32 _b_3 = r1;
  Term _b_4 = r2;
  Term _b_5 = r3;
  WL_SPIN
    if (_b_3 == 0) {
      u64 _nd_0 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = _b_4;
      u64 _nd_1 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_1 + 0] = _p_0;
      e.mem[_nd_1 + 1] = term_ctr(CID_F3_Get, _nd_0);
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Sel, _nd_1);
      o[2] = 0;
    } else if (_b_3 == 1) {
      u64 _nd_2 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_2 + 0] = _p_0;
      e.mem[_nd_2 + 1] = term_pak(CID_F3_Zap, 0);
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Sel, _nd_2);
      o[2] = 0;
    } else if (_b_3 == 2) {
      u64 _nd_3 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_3 + 0] = _b_4;
      e.mem[_nd_3 + 1] = _b_5;
      u64 _nd_4 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_4 + 0] = _p_0;
      e.mem[_nd_4 + 1] = term_ctr(CID_F3_On, _nd_3);
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Sel, _nd_4);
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
      e.mem[_nd_5 + 0] = _b_5;
      u64 _nd_6 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_6 + 0] = _b_4;
      e.mem[_nd_6 + 1] = term_ctr(CID_F3_Opt, _nd_5);
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = _p_0;
      e.mem[_nd_7 + 1] = term_ctr(CID_F3_Sel, _nd_6);
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Sel, _nd_7);
      o[2] = 0;
    } else if (_b_3 == 6) {
      u64 _nd_8 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_8 + 0] = _b_5;
      u64 _nd_9 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_9 + 0] = _b_4;
      e.mem[_nd_9 + 1] = term_ctr(CID_F3_Opn, _nd_8);
      u64 _nd_10 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_10 + 0] = _p_0;
      e.mem[_nd_10 + 1] = term_ctr(CID_F3_Sel, _nd_9);
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Sel, _nd_10);
      o[2] = 0;
    } else {
      u64 _nd_11 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_11 + 0] = _p_0;
      e.mem[_nd_11 + 1] = _b_4;
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Sel, _nd_11);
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
      Term _o_0[2];
      if (spin_12(e, _o_0, _s_1) == 0) {
        return 0;
      }
      o[0] = (u32)_o_0[0];
      o[1] = _o_0[1];
    } else if (_s_0 == 1) {
      o[0] = 2;
      o[1] = 0;
    } else if (_s_0 == 2) {
      Term _o_1[2];
      if (spin_13(e, _o_1, _s_1, _s_2) == 0) {
        return 0;
      }
      o[0] = (u32)_o_1[0];
      o[1] = _o_1[1];
    } else if (_s_0 == 3) {
      u64 _nd_0 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_0 + 0] = _s_1;
      o[0] = 3;
      o[1] = term_ctr(CID_F3_Opt, _nd_0);
    } else if (_s_0 == 4) {
      u64 _nd_1 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_1 + 0] = _s_1;
      o[0] = 3;
      o[1] = term_ctr(CID_F3_Opn, _nd_1);
    } else if (_s_0 == 5) {
      u64 _nd_2 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_2 + 0] = _s_2;
      u64 _nd_3 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_3 + 0] = _s_1;
      e.mem[_nd_3 + 1] = term_ctr(CID_F3_Opt, _nd_2);
      o[0] = 3;
      o[1] = term_ctr(CID_F3_Sel, _nd_3);
    } else if (_s_0 == 6) {
      u64 _nd_4 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_4 + 0] = _s_2;
      u64 _nd_5 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_5 + 0] = _s_1;
      e.mem[_nd_5 + 1] = term_ctr(CID_F3_Opn, _nd_4);
      o[0] = 3;
      o[1] = term_ctr(CID_F3_Sel, _nd_5);
    } else {
      o[0] = 3;
      o[1] = _s_1;
    }
  break;
  }
  return 1;
}

INLINE Term spin_29(Env e, THR Term* o, u32 r0, Term r1, u32 r2, Term r3) {
  u32 wpoll = 0;
  u32 _a_3 = r0;
  Term _a_4 = r1;
  u32 _b_3 = r2;
  Term _b_4 = r3;
  WL_SPIN
    if (_a_3 == 0) {
      if (_b_3 == 0) {
        u64 _nd_6 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_6 + 0] = _a_4;
        e.mem[_nd_6 + 1] = _b_4;
        o[0] = 2;
        o[1] = term_ctr(CID_F3_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_F3_Dup, _nd_6);
      } else if (_b_3 == 1) {
        u64 _nd_7 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_7 + 0] = _a_4;
        e.mem[_nd_7 + 1] = _b_4;
        o[0] = 7;
        o[1] = term_ctr(CID_F3_Par, _nd_7);
        o[2] = 0;
      } else if (_b_3 == 2) {
        u64 _nd_8 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_8 + 0] = _a_4;
        o[0] = 2;
        o[1] = term_ctr(CID_F3_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_F3_KR, _nd_8);
      } else {
        u64 _nd_9 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_9 + 0] = term_ctr(CID_F3_PL, STAT_OFF + 0);
        e.mem[_nd_9 + 1] = _a_4;
        u64 _nd_10 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_10 + 0] = term_ctr(CID_F3_On, _nd_9);
        e.mem[_nd_10 + 1] = _b_4;
        o[0] = 7;
        o[1] = term_ctr(CID_F3_Dup, _nd_10);
        o[2] = 0;
      }
    } else if (_a_3 == 1) {
      if (_b_3 == 0) {
        u64 _nd_11 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_11 + 0] = _a_4;
        e.mem[_nd_11 + 1] = _b_4;
        o[0] = 7;
        o[1] = term_ctr(CID_F3_Swp, _nd_11);
        o[2] = 0;
      } else if (_b_3 == 1) {
        u64 _nd_12 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_12 + 0] = _a_4;
        e.mem[_nd_12 + 1] = _b_4;
        o[0] = 2;
        o[1] = term_ctr(CID_F3_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_F3_Dup, _nd_12);
      } else if (_b_3 == 2) {
        u64 _nd_13 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_13 + 0] = _a_4;
        o[0] = 2;
        o[1] = term_ctr(CID_F3_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_F3_KR, _nd_13);
      } else {
        u64 _nd_14 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_14 + 0] = term_ctr(CID_F3_PR, STAT_OFF + 0);
        e.mem[_nd_14 + 1] = _a_4;
        u64 _nd_15 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_15 + 0] = term_ctr(CID_F3_On, _nd_14);
        e.mem[_nd_15 + 1] = _b_4;
        o[0] = 7;
        o[1] = term_ctr(CID_F3_Dup, _nd_15);
        o[2] = 0;
      }
    } else if (_a_3 == 2) {
      if (_b_3 == 0) {
        u64 _nd_16 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_16 + 0] = _b_4;
        o[0] = 2;
        o[1] = term_ctr(CID_F3_PL, STAT_OFF + 0);
        o[2] = term_ctr(CID_F3_KL, _nd_16);
      } else if (_b_3 == 1) {
        u64 _nd_17 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_17 + 0] = _b_4;
        o[0] = 2;
        o[1] = term_ctr(CID_F3_PR, STAT_OFF + 0);
        o[2] = term_ctr(CID_F3_KL, _nd_17);
      } else if (_b_3 == 2) {
        o[0] = 7;
        o[1] = term_ctr(CID_F3_KR, STAT_OFF + 1);
        o[2] = 0;
      } else {
        u64 _nd_18 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_18 + 0] = _b_4;
        o[0] = 7;
        o[1] = term_ctr(CID_F3_KL, _nd_18);
        o[2] = 0;
      }
    } else {
      if (_b_3 == 0) {
        u64 _nd_19 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_19 + 0] = term_ctr(CID_F3_PL, STAT_OFF + 0);
        e.mem[_nd_19 + 1] = _b_4;
        u64 _nd_20 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_20 + 0] = _a_4;
        e.mem[_nd_20 + 1] = term_ctr(CID_F3_On, _nd_19);
        o[0] = 7;
        o[1] = term_ctr(CID_F3_Dup, _nd_20);
        o[2] = 0;
      } else if (_b_3 == 1) {
        u64 _nd_21 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_21 + 0] = term_ctr(CID_F3_PR, STAT_OFF + 0);
        e.mem[_nd_21 + 1] = _b_4;
        u64 _nd_22 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_22 + 0] = _a_4;
        e.mem[_nd_22 + 1] = term_ctr(CID_F3_On, _nd_21);
        o[0] = 7;
        o[1] = term_ctr(CID_F3_Dup, _nd_22);
        o[2] = 0;
      } else if (_b_3 == 2) {
        u64 _nd_23 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_23 + 0] = _a_4;
        o[0] = 7;
        o[1] = term_ctr(CID_F3_KR, _nd_23);
        o[2] = 0;
      } else {
        u64 _nd_24 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_24 + 0] = _a_4;
        e.mem[_nd_24 + 1] = _b_4;
        o[0] = 7;
        o[1] = term_ctr(CID_F3_Dup, _nd_24);
        o[2] = 0;
      }
    }
  break;
  }
  return 1;
}

INLINE Term spin_30(Env e, THR Term* o, u32 r0, Term r1) {
  u32 wpoll = 0;
  u32 _a_0 = r0;
  Term _a_1 = r1;
  WL_SPIN
    o[0] = _a_1;
  break;
  }
  return 1;
}

INLINE Term spin_31(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _r_0 = r0;
  Term _f_0 = r1;
  WL_SPIN
    if (term_aux(_f_0) == CID_F3_Zap) {
      o[0] = _r_0;
    } else if (term_aux(_f_0) == CID_F3_Get) {
      Term _fb_0[1];
      u64 _sp_0 = ctr_take(e, _f_0, 1, _fb_0);
      Term _f_1 = _fb_0[0];
      term_sink(e, _f_1);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_0);
    } else if (term_aux(_f_0) == CID_F3_On) {
      u64 _sp_1 = term_loc(_f_0);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _f_3 = e.mem[_sp_1 + 1];
      term_sink(e, _f_2);
      term_sink(e, _f_3);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_1);
    } else if (term_aux(_f_0) == CID_F3_Seq) {
      u64 _sp_2 = term_loc(_f_0);
      Term _f_4 = e.mem[_sp_2 + 0];
      Term _f_5 = e.mem[_sp_2 + 1];
      term_sink(e, _f_4);
      term_sink(e, _f_5);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_2);
    } else if (term_aux(_f_0) == CID_F3_Dup) {
      u64 _sp_3 = term_loc(_f_0);
      Term _f_6 = e.mem[_sp_3 + 0];
      Term _f_7 = e.mem[_sp_3 + 1];
      term_sink(e, _f_6);
      term_sink(e, _f_7);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_3);
    } else if (term_aux(_f_0) == CID_F3_Par) {
      u64 _sp_4 = term_loc(_f_0);
      Term _f_8 = e.mem[_sp_4 + 0];
      Term _f_9 = e.mem[_sp_4 + 1];
      term_sink(e, _f_8);
      term_sink(e, _f_9);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_4);
    } else if (term_aux(_f_0) == CID_F3_Swp) {
      u64 _sp_5 = term_loc(_f_0);
      Term _f_10 = e.mem[_sp_5 + 0];
      Term _f_11 = e.mem[_sp_5 + 1];
      term_sink(e, _f_10);
      term_sink(e, _f_11);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_5);
    } else if (term_aux(_f_0) == CID_F3_KR) {
      Term _fb_1[1];
      u64 _sp_6 = ctr_take(e, _f_0, 1, _fb_1);
      Term _f_12 = _fb_1[0];
      term_sink(e, _f_12);
      o[0] = _r_0;
      spare_free(e, cls_fit(1), _sp_6);
    } else if (term_aux(_f_0) == CID_F3_KL) {
      u64 _sp_7 = term_loc(_f_0);
      Term _f_13 = e.mem[_sp_7 + 0];
      term_sink(e, _f_13);
      o[0] = _r_0;
      heap_free(e, cls_fit(1), _sp_7);
    } else if (term_aux(_f_0) == CID_F3_Sel) {
      u64 _sp_8 = term_loc(_f_0);
      Term _f_14 = e.mem[_sp_8 + 0];
      Term _f_15 = e.mem[_sp_8 + 1];
      term_sink(e, _f_14);
      term_sink(e, _f_15);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_8);
    } else if (term_aux(_f_0) == CID_F3_Tst) {
      u64 _sp_9 = term_loc(_f_0);
      Term _f_16 = e.mem[_sp_9 + 0];
      Term _f_17 = e.mem[_sp_9 + 1];
      term_sink(e, _f_16);
      term_sink(e, _f_17);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_9);
    } else if (term_aux(_f_0) == CID_F3_Alt) {
      u64 _sp_10 = term_loc(_f_0);
      Term _f_18 = e.mem[_sp_10 + 0];
      Term _f_19 = e.mem[_sp_10 + 1];
      term_sink(e, _f_18);
      term_sink(e, _f_19);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_10);
    } else if (term_aux(_f_0) == CID_F3_Opt) {
      u64 _sp_11 = term_loc(_f_0);
      Term _f_20 = e.mem[_sp_11 + 0];
      term_sink(e, _f_20);
      o[0] = _r_0;
      heap_free(e, cls_fit(1), _sp_11);
    } else if (term_aux(_f_0) == CID_F3_Opn) {
      u64 _sp_12 = term_loc(_f_0);
      Term _f_21 = e.mem[_sp_12 + 0];
      term_sink(e, _f_21);
      o[0] = _r_0;
      heap_free(e, cls_fit(1), _sp_12);
    } else if (term_aux(_f_0) == CID_F3_Rep) {
      u64 _sp_13 = term_loc(_f_0);
      Term _f_22 = e.mem[_sp_13 + 0];
      term_sink(e, _f_22);
      o[0] = _r_0;
      heap_free(e, cls_fit(1), _sp_13);
    } else if (term_aux(_f_0) == CID_F3_TwW) {
      u64 _sp_14 = term_loc(_f_0);
      Term _f_23 = e.mem[_sp_14 + 0];
      Term _f_24 = e.mem[_sp_14 + 1];
      term_sink(e, _f_23);
      term_sink(e, _f_24);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_14);
    } else {
      u64 _sp_15 = term_loc(_f_0);
      Term _f_25 = e.mem[_sp_15 + 0];
      Term _f_26 = e.mem[_sp_15 + 1];
      term_sink(e, _f_25);
      term_sink(e, _f_26);
      o[0] = _r_0;
      heap_free(e, cls_fit(2), _sp_15);
    }
  break;
  }
  return 1;
}

INLINE Term spin_32(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _r_1 = r0;
  Term _m_2 = r1;
  WL_SPIN
    if (term_aux(_m_2) == CID_F3_PRun) {
      o[0] = _r_1;
    } else if (term_aux(_m_2) == CID_F3_PWalk1) {
      u64 _sp_16 = term_loc(_m_2);
      Term _f_27 = e.mem[_sp_16 + 0];
      term_sink(e, _f_27);
      o[0] = _r_1;
      heap_free(e, cls_fit(1), _sp_16);
    } else if (term_aux(_m_2) == CID_F3_PWalk2) {
      u64 _sp_17 = term_loc(_m_2);
      Term _f_28 = e.mem[_sp_17 + 0];
      Term _f_29 = e.mem[_sp_17 + 1];
      term_sink(e, _f_28);
      term_sink(e, _f_29);
      o[0] = _r_1;
      heap_free(e, cls_fit(2), _sp_17);
    } else {
      u64 _sp_18 = term_loc(_m_2);
      Term _f_30 = e.mem[_sp_18 + 0];
      Term _f_31 = e.mem[_sp_18 + 1];
      term_sink(e, _f_30);
      term_sink(e, _f_31);
      o[0] = _r_1;
      heap_free(e, cls_fit(2), _sp_18);
    }
  break;
  }
  return 1;
}

INLINE Term spin_33(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _a_1 = r0;
  Term _b_1 = r1;
  WL_SPIN
    Term _o_0[1];
    if (spin_23(e, _o_0, _a_1, _b_1, 1) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_34(Env e, THR Term* o, u32 r0) {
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

INLINE Term spin_35(Env e, THR Term* o, u32 r0) {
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

INLINE Term spin_36(Env e, THR Term* o, Term r0, Term r1) {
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

INLINE Term spin_37(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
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
    if (spin_28(e, _o_0, _a_0, _a_1, _a_2) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_0[0];
    _v_1 = _o_0[1];
    u32 _v_2 = 0;
    Term _v_3 = 0;
    Term _o_1[2];
    if (spin_28(e, _o_1, _b_0, _b_1, _b_2) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_1[0];
    _v_3 = _o_1[1];
    Term _o_2[3];
    if (spin_29(e, _o_2, _v_0, _v_1, _v_2, _v_3) == 0) {
      return 0;
    }
    o[0] = (u32)_o_2[0];
    o[1] = _o_2[1];
    o[2] = _o_2[2];
  break;
  }
  return 1;
}

INLINE Term spin_38(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
  u32 wpoll = 0;
  u32 _t_13 = r0;
  Term _t_14 = r1;
  Term _t_15 = r2;
  u32 _b_3 = r3;
  Term _b_4 = r4;
  Term _b_5 = r5;
  WL_SPIN
    if (_t_13 == 0) {
      Term _o_11[3];
      if (spin_27(e, _o_11, _t_14, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      o[0] = (u32)_o_11[0];
      o[1] = _o_11[1];
      o[2] = _o_11[2];
    } else if (_t_13 == 1) {
      Term _v_11 = 0;
      Term _o_12[1];
      if (spin_25(e, _o_12, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      _v_11 = _o_12[0];
      u64 _nd_19 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_19 + 0] = term_pak(CID_F3_Zap, 0);
      e.mem[_nd_19 + 1] = _v_11;
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Tst, _nd_19);
      o[2] = 0;
    } else if (_t_13 == 2) {
      u64 _nd_20 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_20 + 0] = _t_14;
      e.mem[_nd_20 + 1] = _t_15;
      Term _v_12 = 0;
      Term _o_13[1];
      if (spin_25(e, _o_13, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      _v_12 = _o_13[0];
      u64 _nd_21 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_21 + 0] = term_ctr(CID_F3_On, _nd_20);
      e.mem[_nd_21 + 1] = _v_12;
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Tst, _nd_21);
      o[2] = 0;
    } else if (_t_13 == 3) {
      u64 _nd_22 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_22 + 0] = _t_14;
      Term _v_13 = 0;
      Term _o_14[1];
      if (spin_25(e, _o_14, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      _v_13 = _o_14[0];
      u64 _nd_23 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_23 + 0] = term_ctr(CID_F3_Opt, _nd_22);
      e.mem[_nd_23 + 1] = _v_13;
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Tst, _nd_23);
      o[2] = 0;
    } else if (_t_13 == 4) {
      u64 _nd_24 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_24 + 0] = _t_14;
      Term _v_14 = 0;
      Term _o_15[1];
      if (spin_25(e, _o_15, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      _v_14 = _o_15[0];
      u64 _nd_25 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_25 + 0] = term_ctr(CID_F3_Opn, _nd_24);
      e.mem[_nd_25 + 1] = _v_14;
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Tst, _nd_25);
      o[2] = 0;
    } else if (_t_13 == 5) {
      u64 _nd_26 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_26 + 0] = _t_15;
      u64 _nd_27 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_27 + 0] = _t_14;
      e.mem[_nd_27 + 1] = term_ctr(CID_F3_Opt, _nd_26);
      Term _v_15 = 0;
      Term _o_16[1];
      if (spin_25(e, _o_16, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      _v_15 = _o_16[0];
      u64 _nd_28 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_28 + 0] = term_ctr(CID_F3_Sel, _nd_27);
      e.mem[_nd_28 + 1] = _v_15;
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Tst, _nd_28);
      o[2] = 0;
    } else if (_t_13 == 6) {
      u64 _nd_29 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_29 + 0] = _t_15;
      u64 _nd_30 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_30 + 0] = _t_14;
      e.mem[_nd_30 + 1] = term_ctr(CID_F3_Opn, _nd_29);
      Term _v_16 = 0;
      Term _o_17[1];
      if (spin_25(e, _o_17, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      _v_16 = _o_17[0];
      u64 _nd_31 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_31 + 0] = term_ctr(CID_F3_Sel, _nd_30);
      e.mem[_nd_31 + 1] = _v_16;
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Tst, _nd_31);
      o[2] = 0;
    } else {
      Term _v_17 = 0;
      Term _o_18[1];
      if (spin_25(e, _o_18, _b_3, _b_4, _b_5) == 0) {
        return 0;
      }
      _v_17 = _o_18[0];
      u64 _nd_32 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_32 + 0] = _t_14;
      e.mem[_nd_32 + 1] = _v_17;
      o[0] = 7;
      o[1] = term_ctr(CID_F3_Tst, _nd_32);
      o[2] = 0;
    }
  break;
  }
  return 1;
}

INLINE Term spin_39(Env e, THR Term* o, u32 r0, Term r1, Term r2, u32 r3, Term r4, Term r5) {
  u32 wpoll = 0;
  u32 _a_3 = r0;
  Term _a_4 = r1;
  Term _a_5 = r2;
  u32 _b_6 = r3;
  Term _b_7 = r4;
  Term _b_8 = r5;
  WL_SPIN
    u32 _v_18 = 0;
    Term _o_20[1];
    if (spin_24(e, _o_20, _a_3, _a_4, _a_5) == 0) {
      return 0;
    }
    _v_18 = (u32)_o_20[0];
    u32 _v_19 = 0;
    Term _o_21[1];
    if (spin_24(e, _o_21, _b_6, _b_7, _b_8) == 0) {
      return 0;
    }
    _v_19 = (u32)_o_21[0];
    Term _v_20 = 0;
    Term _o_22[1];
    if (spin_25(e, _o_22, _a_3, _a_4, _a_5) == 0) {
      return 0;
    }
    _v_20 = _o_22[0];
    Term _v_21 = 0;
    Term _o_23[1];
    if (spin_25(e, _o_23, _b_6, _b_7, _b_8) == 0) {
      return 0;
    }
    _v_21 = _o_23[0];
    Term _o_24[3];
    if (spin_26(e, _o_24, _v_18, _v_19, _v_20, _v_21) == 0) {
      return 0;
    }
    o[0] = (u32)_o_24[0];
    o[1] = _o_24[1];
    o[2] = _o_24[2];
  break;
  }
  return 1;
}

INLINE Term spin_40(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _a_0 = r0;
  Term _b_0 = r1;
  WL_SPIN
    Term _o_0[1];
    if (spin_35(e, _o_0, ((_a_0 > _b_0) + (_a_0 >= _b_0))) == 0) {
      return 0;
    }
    o[0] = (u32)_o_0[0];
  break;
  }
  return 1;
}

INLINE Term spin_41(Env e, THR Term* o, Term r0, Term r1) {
  u32 wpoll = 0;
  Term _a_1 = r0;
  Term _b_1 = r1;
  WL_SPIN
    u32 _v_3 = 0;
    Term _o_2[1];
    if (spin_33(e, _o_2, _a_1, _b_1) == 0) {
      return 0;
    }
    _v_3 = (u32)_o_2[0];
    Term _o_3[1];
    if (spin_34(e, _o_3, _v_3) == 0) {
      return 0;
    }
    o[0] = (u32)_o_3[0];
  break;
  }
  return 1;
}

INLINE Term spin_42(Env e, THR Term* o, u32 r0, u32 r1) {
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

INLINE Term spin_43(Env e, THR Term* o, Term r0) {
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
        WL_AGAIN(spin_43);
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

INLINE Term spin_44(Env e, THR Term* o, Term r0, u32 r1) {
  u32 wpoll = 0;
  Term _d_0 = r0;
  u32 _acc_0 = r1;
  WL_SPIN
    if (term_aux(_d_0) == CID_______Spec_Atom) {
      o[0] = _acc_0;
    } else {
      u64 _sp_0 = term_peek(e.mem, _d_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      r0 = _f_0;
      r1 = U32_BIN(_acc_0, +, 1ull);
      _d_0 = r0;
      _acc_0 = r1;
      WL_AGAIN(spin_44);
    }
  break;
  }
  return 1;
}

INLINE Term spin_45(Env e, THR Term* o, Term r0, u32 r1) {
  u32 wpoll = 0;
  Term _d_1 = r0;
  u32 _acc_1 = r1;
  WL_SPIN
    if (term_aux(_d_1) == CID_______Spec_Atom) {
      o[0] = _acc_1;
    } else {
      u64 _sp_1 = term_peek(e.mem, _d_1);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _f_3 = e.mem[_sp_1 + 1];
      r0 = _f_3;
      r1 = U32_BIN(_acc_1, +, 1ull);
      _d_1 = r0;
      _acc_1 = r1;
      WL_AGAIN(spin_45);
    }
  break;
  }
  return 1;
}

INLINE Term spin_46(Env e, THR Term* o, u32 r0, Term r1, Term r2) {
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

INLINE Term spin_47(Env e, THR Term* o, Term r0, Term r1) {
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
      e.mem[_nd_0 + 1] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
      r0 = _p_0;
      r1 = term_ctr(CID_______Spec_Pair, _nd_0);
      _n_0 = r0;
      _acc_0 = r1;
      WL_AGAIN(spin_47);
    }
  break;
  }
  return 1;
}

INLINE Term spin_48(Env e, THR Term* o, Term r0) {
  u32 wpoll = 0;
  Term _r_2 = r0;
  WL_SPIN
    if (term_aux(_r_2) == CID_______Spec_Atom) {
      o[0] = term_ctr(CID_SCon, STAT_OFF + 53);
    } else {
      u64 _sp_0 = term_peek(e.mem, _r_2);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _f_1 = e.mem[_sp_0 + 1];
      o[0] = term_ctr(CID_SCon, STAT_OFF + 61);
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
  WL_CASE(FID_F3_cat)
    Term _p_0 = r0;
    Term _q_0 = r1;
    WL_OPEN
    WL_SPIN
    if (term_aux(_p_0) == CID_F3_PEnd) {
      r0 = _q_0;
      WL_RETN(1);
    } else if (term_aux(_p_0) == CID_F3_PL) {
      u64 _sp_0 = term_peek(e.mem, _p_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_cat_k26;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_F3_cat_k26, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_cat_k26, _t_0);
        WL_IDX = 0;
      }
      r0 = _f_0;
      r1 = _q_0;
      _p_0 = r0;
      _q_0 = r1;
      WL_AGAIN(FID_F3_cat);
    } else {
      u64 _sp_1 = term_peek(e.mem, _p_0);
      Term _f_1 = e.mem[_sp_1 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_cat_k27;
        WL_PUSHN(1);
      } else {
        u64 _t_1 = task_node(e, FID_F3_cat_k27, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_cat_k27, _t_1);
        WL_IDX = 0;
      }
      r0 = _f_1;
      r1 = _q_0;
      _p_0 = r0;
      _q_0 = r1;
      WL_AGAIN(FID_F3_cat);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_cat_k26)
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_0);
    r0 = term_ctr(CID_F3_PL, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_cat_k27)
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_1 + 0] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_F3_PR, _nd_1);
    WL_RETN(1);
  }}
#endif

  WL_CASE(FID_F3_weigh)
    Term _c_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_c_0) == CID_F3_Zap) {
      Term _o_0[2];
      if (spin_14(e, _o_0) == 0) {
        return 0;
      }
      r0 = (u32)_o_0[0];
      r1 = _o_0[1];
      WL_RETN(2);
    } else if (term_aux(_c_0) == CID_F3_Get) {
      u64 _sp_0 = term_peek(e.mem, _c_0);
      Term _f_0 = e.mem[_sp_0 + 0];
      Term _o_1[2];
      if (spin_14(e, _o_1) == 0) {
        return 0;
      }
      r0 = (u32)_o_1[0];
      r1 = _o_1[1];
      WL_RETN(2);
    } else if (term_aux(_c_0) == CID_F3_On) {
      u64 _sp_1 = term_peek(e.mem, _c_0);
      Term _f_1 = e.mem[_sp_1 + 0];
      Term _f_2 = e.mem[_sp_1 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k37;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_F3_weigh_k37, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k37, _t_0);
        WL_IDX = 0;
      }
      r0 = _f_2;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Seq) {
      u64 _sp_2 = term_peek(e.mem, _c_0);
      Term _f_3 = e.mem[_sp_2 + 0];
      Term _f_4 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_4;
        STK(1) = FID_F3_weigh_k38;
        WL_PUSHN(2);
      } else {
        u64 _t_1 = task_node(e, FID_F3_weigh_k38, WL_CONT, WL_IDX, 1);
        e.mem[_t_1 + 0] = _f_4;
        WL_CONT = term_tsk(FID_F3_weigh_k38, _t_1);
        WL_IDX = 1;
      }
      r0 = _f_3;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Dup) {
      u64 _sp_3 = term_peek(e.mem, _c_0);
      Term _f_6 = e.mem[_sp_3 + 0];
      Term _f_7 = e.mem[_sp_3 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_7;
        STK(1) = FID_F3_weigh_k40;
        WL_PUSHN(2);
      } else {
        u64 _t_4 = task_node(e, FID_F3_weigh_k40, WL_CONT, WL_IDX, 1);
        e.mem[_t_4 + 0] = _f_7;
        WL_CONT = term_tsk(FID_F3_weigh_k40, _t_4);
        WL_IDX = 1;
      }
      r0 = _f_6;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Par) {
      u64 _sp_4 = term_peek(e.mem, _c_0);
      Term _f_9 = e.mem[_sp_4 + 0];
      Term _f_10 = e.mem[_sp_4 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_10;
        STK(1) = FID_F3_weigh_k42;
        WL_PUSHN(2);
      } else {
        u64 _t_7 = task_node(e, FID_F3_weigh_k42, WL_CONT, WL_IDX, 1);
        e.mem[_t_7 + 0] = _f_10;
        WL_CONT = term_tsk(FID_F3_weigh_k42, _t_7);
        WL_IDX = 1;
      }
      r0 = _f_9;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Swp) {
      u64 _sp_5 = term_peek(e.mem, _c_0);
      Term _f_12 = e.mem[_sp_5 + 0];
      Term _f_13 = e.mem[_sp_5 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_13;
        STK(1) = FID_F3_weigh_k44;
        WL_PUSHN(2);
      } else {
        u64 _t_10 = task_node(e, FID_F3_weigh_k44, WL_CONT, WL_IDX, 1);
        e.mem[_t_10 + 0] = _f_13;
        WL_CONT = term_tsk(FID_F3_weigh_k44, _t_10);
        WL_IDX = 1;
      }
      r0 = _f_12;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_KR) {
      u64 _sp_6 = term_peek(e.mem, _c_0);
      Term _f_15 = e.mem[_sp_6 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k46;
        WL_PUSHN(1);
      } else {
        u64 _t_13 = task_node(e, FID_F3_weigh_k46, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k46, _t_13);
        WL_IDX = 0;
      }
      r0 = _f_15;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_KL) {
      u64 _sp_7 = term_peek(e.mem, _c_0);
      Term _f_16 = e.mem[_sp_7 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k47;
        WL_PUSHN(1);
      } else {
        u64 _t_14 = task_node(e, FID_F3_weigh_k47, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k47, _t_14);
        WL_IDX = 0;
      }
      r0 = _f_16;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Sel) {
      u64 _sp_8 = term_peek(e.mem, _c_0);
      Term _f_17 = e.mem[_sp_8 + 0];
      Term _f_18 = e.mem[_sp_8 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k48;
        WL_PUSHN(1);
      } else {
        u64 _t_15 = task_node(e, FID_F3_weigh_k48, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k48, _t_15);
        WL_IDX = 0;
      }
      r0 = _f_18;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Tst) {
      u64 _sp_9 = term_peek(e.mem, _c_0);
      Term _f_19 = e.mem[_sp_9 + 0];
      Term _f_20 = e.mem[_sp_9 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_20;
        STK(1) = FID_F3_weigh_k49;
        WL_PUSHN(2);
      } else {
        u64 _t_16 = task_node(e, FID_F3_weigh_k49, WL_CONT, WL_IDX, 1);
        e.mem[_t_16 + 0] = _f_20;
        WL_CONT = term_tsk(FID_F3_weigh_k49, _t_16);
        WL_IDX = 1;
      }
      r0 = _f_19;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Alt) {
      u64 _sp_10 = term_peek(e.mem, _c_0);
      Term _f_22 = e.mem[_sp_10 + 0];
      Term _f_23 = e.mem[_sp_10 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_23;
        STK(1) = FID_F3_weigh_k51;
        WL_PUSHN(2);
      } else {
        u64 _t_19 = task_node(e, FID_F3_weigh_k51, WL_CONT, WL_IDX, 1);
        e.mem[_t_19 + 0] = _f_23;
        WL_CONT = term_tsk(FID_F3_weigh_k51, _t_19);
        WL_IDX = 1;
      }
      r0 = _f_22;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Opt) {
      u64 _sp_11 = term_peek(e.mem, _c_0);
      Term _f_25 = e.mem[_sp_11 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k53;
        WL_PUSHN(1);
      } else {
        u64 _t_22 = task_node(e, FID_F3_weigh_k53, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k53, _t_22);
        WL_IDX = 0;
      }
      r0 = _f_25;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Opn) {
      u64 _sp_12 = term_peek(e.mem, _c_0);
      Term _f_26 = e.mem[_sp_12 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k54;
        WL_PUSHN(1);
      } else {
        u64 _t_23 = task_node(e, FID_F3_weigh_k54, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k54, _t_23);
        WL_IDX = 0;
      }
      r0 = _f_26;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_Rep) {
      u64 _sp_13 = term_peek(e.mem, _c_0);
      Term _f_27 = e.mem[_sp_13 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k55;
        WL_PUSHN(1);
      } else {
        u64 _t_24 = task_node(e, FID_F3_weigh_k55, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k55, _t_24);
        WL_IDX = 0;
      }
      r0 = _f_27;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else if (term_aux(_c_0) == CID_F3_TwW) {
      u64 _sp_14 = term_peek(e.mem, _c_0);
      Term _f_28 = e.mem[_sp_14 + 0];
      Term _f_29 = e.mem[_sp_14 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k56;
        WL_PUSHN(1);
      } else {
        u64 _t_25 = task_node(e, FID_F3_weigh_k56, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k56, _t_25);
        WL_IDX = 0;
      }
      r0 = _f_29;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    } else {
      u64 _sp_15 = term_peek(e.mem, _c_0);
      Term _f_30 = e.mem[_sp_15 + 0];
      Term _f_31 = e.mem[_sp_15 + 1];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_weigh_k57;
        WL_PUSHN(1);
      } else {
        u64 _t_26 = task_node(e, FID_F3_weigh_k57, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_weigh_k57, _t_26);
        WL_IDX = 0;
      }
      r0 = _f_31;
      _c_0 = r0;
      WL_AGAIN(FID_F3_weigh);
    }
    WL_SPUN
  }}

  WL_CASE(FID_F3_weigh_k37)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_4[2];
    if (spin_15(e, _o_4, _h_0, _h_1) == 0) {
      return 0;
    }
    r0 = (u32)_o_4[0];
    r1 = _o_4[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k38)
    WL_POPN(1);
    Term _f_5 = STK(0);
    u32 _h_2 = r0;
    Term _h_3 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_2;
      STK(1) = _h_3;
      STK(2) = FID_F3_weigh_k39;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_F3_weigh_k39, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _h_2;
      e.mem[_t_2 + 1] = _h_3;
      WL_CONT = term_tsk(FID_F3_weigh_k39, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_weigh)) {
      u64 _t_3 = task_node(e, FID_F3_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _f_5;
      return term_tsk(FID_F3_weigh, _t_3);
    }
    r0 = _f_5;
    WL_JMP(FID_F3_weigh);
  }}

  WL_CASE(FID_F3_weigh_k39)
    WL_POPN(2);
    u32 _h_6 = STK(0);
    Term _h_7 = STK(1);
    u32 _h_4 = r0;
    Term _h_5 = r1;
    WL_OPEN
    Term _o_7[2];
    if (spin_16(e, _o_7, _h_6, _h_7, _h_4, _h_5) == 0) {
      return 0;
    }
    r0 = (u32)_o_7[0];
    r1 = _o_7[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k40)
    WL_POPN(1);
    Term _f_8 = STK(0);
    u32 _h_8 = r0;
    Term _h_9 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_8;
      STK(1) = _h_9;
      STK(2) = FID_F3_weigh_k41;
      WL_PUSHN(3);
    } else {
      u64 _t_5 = task_node(e, FID_F3_weigh_k41, WL_CONT, WL_IDX, 1);
      e.mem[_t_5 + 0] = _h_8;
      e.mem[_t_5 + 1] = _h_9;
      WL_CONT = term_tsk(FID_F3_weigh_k41, _t_5);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_weigh)) {
      u64 _t_6 = task_node(e, FID_F3_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_6 + 0] = _f_8;
      return term_tsk(FID_F3_weigh, _t_6);
    }
    r0 = _f_8;
    WL_JMP(FID_F3_weigh);
  }}

  WL_CASE(FID_F3_weigh_k41)
    WL_POPN(2);
    u32 _h_12 = STK(0);
    Term _h_13 = STK(1);
    u32 _h_10 = r0;
    Term _h_11 = r1;
    WL_OPEN
    Term _o_13[2];
    if (spin_17(e, _o_13, _h_12, _h_13, _h_10, _h_11) == 0) {
      return 0;
    }
    r0 = (u32)_o_13[0];
    r1 = _o_13[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k42)
    WL_POPN(1);
    Term _f_11 = STK(0);
    u32 _h_14 = r0;
    Term _h_15 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_14;
      STK(1) = _h_15;
      STK(2) = FID_F3_weigh_k43;
      WL_PUSHN(3);
    } else {
      u64 _t_8 = task_node(e, FID_F3_weigh_k43, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _h_14;
      e.mem[_t_8 + 1] = _h_15;
      WL_CONT = term_tsk(FID_F3_weigh_k43, _t_8);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_weigh)) {
      u64 _t_9 = task_node(e, FID_F3_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = _f_11;
      return term_tsk(FID_F3_weigh, _t_9);
    }
    r0 = _f_11;
    WL_JMP(FID_F3_weigh);
  }}

  WL_CASE(FID_F3_weigh_k43)
    WL_POPN(2);
    u32 _h_18 = STK(0);
    Term _h_19 = STK(1);
    u32 _h_16 = r0;
    Term _h_17 = r1;
    WL_OPEN
    Term _o_14[2];
    if (spin_17(e, _o_14, _h_18, _h_19, _h_16, _h_17) == 0) {
      return 0;
    }
    r0 = (u32)_o_14[0];
    r1 = _o_14[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k44)
    WL_POPN(1);
    Term _f_14 = STK(0);
    u32 _h_20 = r0;
    Term _h_21 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_20;
      STK(1) = _h_21;
      STK(2) = FID_F3_weigh_k45;
      WL_PUSHN(3);
    } else {
      u64 _t_11 = task_node(e, FID_F3_weigh_k45, WL_CONT, WL_IDX, 1);
      e.mem[_t_11 + 0] = _h_20;
      e.mem[_t_11 + 1] = _h_21;
      WL_CONT = term_tsk(FID_F3_weigh_k45, _t_11);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_weigh)) {
      u64 _t_12 = task_node(e, FID_F3_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_14;
      return term_tsk(FID_F3_weigh, _t_12);
    }
    r0 = _f_14;
    WL_JMP(FID_F3_weigh);
  }}

  WL_CASE(FID_F3_weigh_k45)
    WL_POPN(2);
    u32 _h_24 = STK(0);
    Term _h_25 = STK(1);
    u32 _h_22 = r0;
    Term _h_23 = r1;
    WL_OPEN
    Term _o_15[2];
    if (spin_17(e, _o_15, _h_24, _h_25, _h_22, _h_23) == 0) {
      return 0;
    }
    r0 = (u32)_o_15[0];
    r1 = _o_15[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k46)
    u32 _h_26 = r0;
    Term _h_27 = r1;
    WL_OPEN
    Term _o_16[2];
    if (spin_15(e, _o_16, _h_26, _h_27) == 0) {
      return 0;
    }
    r0 = (u32)_o_16[0];
    r1 = _o_16[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k47)
    u32 _h_28 = r0;
    Term _h_29 = r1;
    WL_OPEN
    Term _o_17[2];
    if (spin_15(e, _o_17, _h_28, _h_29) == 0) {
      return 0;
    }
    r0 = (u32)_o_17[0];
    r1 = _o_17[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k48)
    u32 _h_30 = r0;
    Term _h_31 = r1;
    WL_OPEN
    Term _o_18[2];
    if (spin_15(e, _o_18, _h_30, _h_31) == 0) {
      return 0;
    }
    r0 = (u32)_o_18[0];
    r1 = _o_18[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k49)
    WL_POPN(1);
    Term _f_21 = STK(0);
    u32 _h_32 = r0;
    Term _h_33 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_32;
      STK(1) = _h_33;
      STK(2) = FID_F3_weigh_k50;
      WL_PUSHN(3);
    } else {
      u64 _t_17 = task_node(e, FID_F3_weigh_k50, WL_CONT, WL_IDX, 1);
      e.mem[_t_17 + 0] = _h_32;
      e.mem[_t_17 + 1] = _h_33;
      WL_CONT = term_tsk(FID_F3_weigh_k50, _t_17);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_weigh)) {
      u64 _t_18 = task_node(e, FID_F3_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = _f_21;
      return term_tsk(FID_F3_weigh, _t_18);
    }
    r0 = _f_21;
    WL_JMP(FID_F3_weigh);
  }}

  WL_CASE(FID_F3_weigh_k50)
    WL_POPN(2);
    u32 _h_36 = STK(0);
    Term _h_37 = STK(1);
    u32 _h_34 = r0;
    Term _h_35 = r1;
    WL_OPEN
    Term _o_19[2];
    if (spin_16(e, _o_19, _h_36, _h_37, _h_34, _h_35) == 0) {
      return 0;
    }
    r0 = (u32)_o_19[0];
    r1 = _o_19[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k51)
    WL_POPN(1);
    Term _f_24 = STK(0);
    u32 _h_38 = r0;
    Term _h_39 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_38;
      STK(1) = _h_39;
      STK(2) = FID_F3_weigh_k52;
      WL_PUSHN(3);
    } else {
      u64 _t_20 = task_node(e, FID_F3_weigh_k52, WL_CONT, WL_IDX, 1);
      e.mem[_t_20 + 0] = _h_38;
      e.mem[_t_20 + 1] = _h_39;
      WL_CONT = term_tsk(FID_F3_weigh_k52, _t_20);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_weigh)) {
      u64 _t_21 = task_node(e, FID_F3_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_21 + 0] = _f_24;
      return term_tsk(FID_F3_weigh, _t_21);
    }
    r0 = _f_24;
    WL_JMP(FID_F3_weigh);
  }}

  WL_CASE(FID_F3_weigh_k52)
    WL_POPN(2);
    u32 _h_42 = STK(0);
    Term _h_43 = STK(1);
    u32 _h_40 = r0;
    Term _h_41 = r1;
    WL_OPEN
    Term _o_20[2];
    if (spin_16(e, _o_20, _h_42, _h_43, _h_40, _h_41) == 0) {
      return 0;
    }
    r0 = (u32)_o_20[0];
    r1 = _o_20[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k53)
    u32 _h_44 = r0;
    Term _h_45 = r1;
    WL_OPEN
    Term _o_21[2];
    if (spin_15(e, _o_21, _h_44, _h_45) == 0) {
      return 0;
    }
    r0 = (u32)_o_21[0];
    r1 = _o_21[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k54)
    u32 _h_46 = r0;
    Term _h_47 = r1;
    WL_OPEN
    Term _o_22[2];
    if (spin_15(e, _o_22, _h_46, _h_47) == 0) {
      return 0;
    }
    r0 = (u32)_o_22[0];
    r1 = _o_22[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k55)
    u32 _h_48 = r0;
    Term _h_49 = r1;
    WL_OPEN
    Term _o_25[2];
    if (spin_18(e, _o_25, _h_48, _h_49) == 0) {
      return 0;
    }
    r0 = (u32)_o_25[0];
    r1 = _o_25[1];
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k56)
    u32 _h_50 = r0;
    Term _h_51 = r1;
    WL_OPEN
    u32 _v_11 = 0;
    Term _o_27[1];
    if (spin_19(e, _o_27, _h_50, _h_51) == 0) {
      return 0;
    }
    _v_11 = (u32)_o_27[0];
    r0 = _v_11;
    r1 = term_pak(CID_F3_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_weigh_k57)
    u32 _h_52 = r0;
    Term _h_53 = r1;
    WL_OPEN
    u32 _v_12 = 0;
    Term _o_28[1];
    if (spin_19(e, _o_28, _h_52, _h_53) == 0) {
      return 0;
    }
    _v_12 = (u32)_o_28[0];
    r0 = _v_12;
    r1 = term_pak(CID_F3_PRun, 0);
    WL_RETN(2);
  }}

  WL_CASE(FID_F3_pexec)
    Term _f_0 = r0;
    Term _m_0 = r1;
    Term _d_0 = r2;
    u32 _c_0 = r3;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_F3_Zap) {
      term_sink(e, _d_0);
      r0 = term_pak(CID_______Spec_Atom, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_F3_Get) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _o_2[1];
      if (spin_20(e, _o_2, _f_1, _d_0) == 0) {
        return 0;
      }
      r0 = _o_2[0];
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_F3_On) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_3 + 0];
      Term _f_5 = e.mem[_sp_3 + 1];
      if (term_aux(_m_0) == CID_F3_PWalk1) {
        u64 _sp_4 = term_peek(e.mem, _m_0);
        Term _f_6 = e.mem[_sp_4 + 0];
        Term _v_2 = 0;
        Term _o_3[1];
        if (spin_20(e, _o_3, _f_4, _d_0) == 0) {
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
        WL_AGAIN(FID_F3_pexec);
      } else {
        Term _v_3 = 0;
        Term _o_4[1];
        if (spin_20(e, _o_4, _f_4, _d_0) == 0) {
          return 0;
        }
        _v_3 = _o_4[0];
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_0 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_0 + 0] = _f_5;
          e.mem[_t_0 + 1] = _v_3;
          e.mem[_t_0 + 2] = 0;
          return term_tsk(FID_F3_exec, _t_0);
        }
        r0 = _f_5;
        r1 = _v_3;
        r2 = 0;
        WL_JMP(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Seq) {
      u64 _sp_5 = term_peek(e.mem, _f_0);
      Term _f_7 = e.mem[_sp_5 + 0];
      Term _f_8 = e.mem[_sp_5 + 1];
      if (term_aux(_m_0) == CID_F3_PWalk2) {
        u64 _sp_6 = term_peek(e.mem, _m_0);
        Term _f_9 = e.mem[_sp_6 + 0];
        Term _f_10 = e.mem[_sp_6 + 1];
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_8;
          STK(1) = _f_10;
          STK(2) = FID_F3_pexec_k60;
          WL_PUSHN(3);
        } else {
          u64 _t_1 = task_node(e, FID_F3_pexec_k60, WL_CONT, WL_IDX, 1);
          e.mem[_t_1 + 0] = _f_8;
          e.mem[_t_1 + 1] = _f_10;
          WL_CONT = term_tsk(FID_F3_pexec_k60, _t_1);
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
        WL_AGAIN(FID_F3_pexec);
      } else {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_8;
          STK(1) = FID_F3_pexec_k61;
          WL_PUSHN(2);
        } else {
          u64 _t_3 = task_node(e, FID_F3_pexec_k61, WL_CONT, WL_IDX, 1);
          e.mem[_t_3 + 0] = _f_8;
          WL_CONT = term_tsk(FID_F3_pexec_k61, _t_3);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_4 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_4 + 0] = _f_7;
          e.mem[_t_4 + 1] = _d_0;
          e.mem[_t_4 + 2] = 0;
          return term_tsk(FID_F3_exec, _t_4);
        }
        r0 = _f_7;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Dup) {
      u64 _sp_7 = term_peek(e.mem, _f_0);
      Term _f_14 = e.mem[_sp_7 + 0];
      Term _f_15 = e.mem[_sp_7 + 1];
      if (term_aux(_m_0) == CID_F3_PWalk2) {
        u64 _sp_8 = term_peek(e.mem, _m_0);
        Term _f_16 = e.mem[_sp_8 + 0];
        Term _f_17 = e.mem[_sp_8 + 1];
        _d_0 = term_keep(e, _d_0, 1);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_15;
          STK(1) = _f_17;
          STK(2) = _d_0;
          STK(3) = FID_F3_pexec_k62;
          WL_PUSHN(4);
        } else {
          u64 _t_6 = task_node(e, FID_F3_pexec_k62, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _f_15;
          e.mem[_t_6 + 1] = _f_17;
          e.mem[_t_6 + 2] = _d_0;
          WL_CONT = term_tsk(FID_F3_pexec_k62, _t_6);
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
        WL_AGAIN(FID_F3_pexec);
      } else if (term_aux(_m_0) == CID_F3_PFork) {
        u64 _sp_9 = term_peek(e.mem, _m_0);
        Term _f_20 = e.mem[_sp_9 + 0];
        Term _f_21 = e.mem[_sp_9 + 1];
        if (!seq) {
          _d_0 = term_keep(e, _d_0, 1);
          u64 _t_9 = task_node(e, FID_F3_pexec_j64, WL_CONT, WL_IDX, 2);
          u64 _t_10 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j64, _t_9), 0, 0);
          e.mem[_t_10 + 0] = _f_14;
          e.mem[_t_10 + 1] = _f_20;
          e.mem[_t_10 + 2] = _d_0;
          e.mem[_t_10 + 3] = 0;
          e.mem[_t_9 + 0] = term_tsk(FID_F3_pexec, _t_10);
          u64 _t_11 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j64, _t_9), 1, 0);
          e.mem[_t_11 + 0] = _f_15;
          e.mem[_t_11 + 1] = _f_21;
          e.mem[_t_11 + 2] = _d_0;
          e.mem[_t_11 + 3] = 0;
          e.mem[_t_9 + 1] = term_tsk(FID_F3_pexec, _t_11);
          return term_tsk(FID_F3_pexec_j64, _t_9);
        }
        _d_0 = term_keep(e, _d_0, 1);
        WL_ROOM(4);
        STK(0) = _f_15;
        STK(1) = _f_21;
        STK(2) = _d_0;
        STK(3) = FID_F3_pexec_k64;
        WL_PUSHN(4);
        r0 = _f_14;
        r1 = _f_20;
        r2 = _d_0;
        r3 = 0;
        _f_0 = r0;
        _m_0 = r1;
        _d_0 = r2;
        _c_0 = r3;
        WL_AGAIN(FID_F3_pexec);
      } else {
        _d_0 = term_keep(e, _d_0, 1);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_15;
          STK(1) = _d_0;
          STK(2) = FID_F3_pexec_k67;
          WL_PUSHN(3);
        } else {
          u64 _t_14 = task_node(e, FID_F3_pexec_k67, WL_CONT, WL_IDX, 1);
          e.mem[_t_14 + 0] = _f_15;
          e.mem[_t_14 + 1] = _d_0;
          WL_CONT = term_tsk(FID_F3_pexec_k67, _t_14);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_15 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_15 + 0] = _f_14;
          e.mem[_t_15 + 1] = _d_0;
          e.mem[_t_15 + 2] = 0;
          return term_tsk(FID_F3_exec, _t_15);
        }
        r0 = _f_14;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Par) {
      u64 _sp_10 = term_peek(e.mem, _f_0);
      Term _f_25 = e.mem[_sp_10 + 0];
      Term _f_26 = e.mem[_sp_10 + 1];
      if (term_aux(_m_0) == CID_F3_PWalk2) {
        u64 _sp_11 = term_peek(e.mem, _m_0);
        Term _f_27 = e.mem[_sp_11 + 0];
        Term _f_28 = e.mem[_sp_11 + 1];
        if (term_aux(_d_0) == CID_______Spec_Atom) {
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_26;
            STK(1) = _f_28;
            STK(2) = FID_F3_pexec_k69;
            WL_PUSHN(3);
          } else {
            u64 _t_18 = task_node(e, FID_F3_pexec_k69, WL_CONT, WL_IDX, 1);
            e.mem[_t_18 + 0] = _f_26;
            e.mem[_t_18 + 1] = _f_28;
            WL_CONT = term_tsk(FID_F3_pexec_k69, _t_18);
            WL_IDX = 2;
          }
          r0 = _f_25;
          r1 = _f_27;
          r2 = term_pak(CID_______Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_F3_pexec);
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
            STK(3) = FID_F3_pexec_k71;
            WL_PUSHN(4);
          } else {
            u64 _t_21 = task_node(e, FID_F3_pexec_k71, WL_CONT, WL_IDX, 1);
            e.mem[_t_21 + 0] = _f_26;
            e.mem[_t_21 + 1] = _f_28;
            e.mem[_t_21 + 2] = _f_32;
            WL_CONT = term_tsk(FID_F3_pexec_k71, _t_21);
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
          WL_AGAIN(FID_F3_pexec);
        }
      } else if (term_aux(_m_0) == CID_F3_PFork) {
        u64 _sp_13 = term_peek(e.mem, _m_0);
        Term _f_36 = e.mem[_sp_13 + 0];
        Term _f_37 = e.mem[_sp_13 + 1];
        if (term_aux(_d_0) == CID_______Spec_Atom) {
          if (!seq) {
            u64 _t_24 = task_node(e, FID_F3_pexec_j73, WL_CONT, WL_IDX, 2);
            u64 _t_25 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j73, _t_24), 0, 0);
            e.mem[_t_25 + 0] = _f_25;
            e.mem[_t_25 + 1] = _f_36;
            e.mem[_t_25 + 2] = term_pak(CID_______Spec_Atom, 0);
            e.mem[_t_25 + 3] = 0;
            e.mem[_t_24 + 0] = term_tsk(FID_F3_pexec, _t_25);
            u64 _t_26 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j73, _t_24), 1, 0);
            e.mem[_t_26 + 0] = _f_26;
            e.mem[_t_26 + 1] = _f_37;
            e.mem[_t_26 + 2] = term_pak(CID_______Spec_Atom, 0);
            e.mem[_t_26 + 3] = 0;
            e.mem[_t_24 + 1] = term_tsk(FID_F3_pexec, _t_26);
            return term_tsk(FID_F3_pexec_j73, _t_24);
          }
          WL_ROOM(3);
          STK(0) = _f_26;
          STK(1) = _f_37;
          STK(2) = FID_F3_pexec_k73;
          WL_PUSHN(3);
          r0 = _f_25;
          r1 = _f_36;
          r2 = term_pak(CID_______Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_F3_pexec);
        } else {
          Term _fb_1[2];
          u64 _sp_14 = ctr_take(e, _d_0, 2, _fb_1);
          Term _f_40 = _fb_1[0];
          Term _f_41 = _fb_1[1];
          spare_free(e, cls_fit(2), _sp_14);
          if (!seq) {
            u64 _t_29 = task_node(e, FID_F3_pexec_j76, WL_CONT, WL_IDX, 2);
            u64 _t_30 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j76, _t_29), 0, 0);
            e.mem[_t_30 + 0] = _f_25;
            e.mem[_t_30 + 1] = _f_36;
            e.mem[_t_30 + 2] = _f_40;
            e.mem[_t_30 + 3] = 0;
            e.mem[_t_29 + 0] = term_tsk(FID_F3_pexec, _t_30);
            u64 _t_31 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j76, _t_29), 1, 0);
            e.mem[_t_31 + 0] = _f_26;
            e.mem[_t_31 + 1] = _f_37;
            e.mem[_t_31 + 2] = _f_41;
            e.mem[_t_31 + 3] = 0;
            e.mem[_t_29 + 1] = term_tsk(FID_F3_pexec, _t_31);
            return term_tsk(FID_F3_pexec_j76, _t_29);
          }
          WL_ROOM(4);
          STK(0) = _f_26;
          STK(1) = _f_37;
          STK(2) = _f_41;
          STK(3) = FID_F3_pexec_k76;
          WL_PUSHN(4);
          r0 = _f_25;
          r1 = _f_36;
          r2 = _f_40;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_F3_pexec);
        }
      } else {
        if (term_aux(_d_0) == CID_______Spec_Atom) {
          if (seq) {
            WL_ROOM(2);
            STK(0) = _f_26;
            STK(1) = FID_F3_pexec_k79;
            WL_PUSHN(2);
          } else {
            u64 _t_34 = task_node(e, FID_F3_pexec_k79, WL_CONT, WL_IDX, 1);
            e.mem[_t_34 + 0] = _f_26;
            WL_CONT = term_tsk(FID_F3_pexec_k79, _t_34);
            WL_IDX = 1;
          }
          if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
            u64 _t_35 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_35 + 0] = _f_25;
            e.mem[_t_35 + 1] = term_pak(CID_______Spec_Atom, 0);
            e.mem[_t_35 + 2] = 0;
            return term_tsk(FID_F3_exec, _t_35);
          }
          r0 = _f_25;
          r1 = term_pak(CID_______Spec_Atom, 0);
          r2 = 0;
          WL_JMP(FID_F3_exec);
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
            STK(2) = FID_F3_pexec_k81;
            WL_PUSHN(3);
          } else {
            u64 _t_38 = task_node(e, FID_F3_pexec_k81, WL_CONT, WL_IDX, 1);
            e.mem[_t_38 + 0] = _f_26;
            e.mem[_t_38 + 1] = _f_47;
            WL_CONT = term_tsk(FID_F3_pexec_k81, _t_38);
            WL_IDX = 2;
          }
          if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
            u64 _t_39 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_39 + 0] = _f_25;
            e.mem[_t_39 + 1] = _f_46;
            e.mem[_t_39 + 2] = 0;
            return term_tsk(FID_F3_exec, _t_39);
          }
          r0 = _f_25;
          r1 = _f_46;
          r2 = 0;
          WL_JMP(FID_F3_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_F3_Swp) {
      u64 _sp_16 = term_peek(e.mem, _f_0);
      Term _f_50 = e.mem[_sp_16 + 0];
      Term _f_51 = e.mem[_sp_16 + 1];
      if (term_aux(_m_0) == CID_F3_PWalk2) {
        u64 _sp_17 = term_peek(e.mem, _m_0);
        Term _f_52 = e.mem[_sp_17 + 0];
        Term _f_53 = e.mem[_sp_17 + 1];
        if (term_aux(_d_0) == CID_______Spec_Atom) {
          if (seq) {
            WL_ROOM(3);
            STK(0) = _f_51;
            STK(1) = _f_53;
            STK(2) = FID_F3_pexec_k83;
            WL_PUSHN(3);
          } else {
            u64 _t_42 = task_node(e, FID_F3_pexec_k83, WL_CONT, WL_IDX, 1);
            e.mem[_t_42 + 0] = _f_51;
            e.mem[_t_42 + 1] = _f_53;
            WL_CONT = term_tsk(FID_F3_pexec_k83, _t_42);
            WL_IDX = 2;
          }
          r0 = _f_50;
          r1 = _f_52;
          r2 = term_pak(CID_______Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_F3_pexec);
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
            STK(3) = FID_F3_pexec_k85;
            WL_PUSHN(4);
          } else {
            u64 _t_45 = task_node(e, FID_F3_pexec_k85, WL_CONT, WL_IDX, 1);
            e.mem[_t_45 + 0] = _f_51;
            e.mem[_t_45 + 1] = _f_53;
            e.mem[_t_45 + 2] = _f_56;
            WL_CONT = term_tsk(FID_F3_pexec_k85, _t_45);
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
          WL_AGAIN(FID_F3_pexec);
        }
      } else if (term_aux(_m_0) == CID_F3_PFork) {
        u64 _sp_19 = term_peek(e.mem, _m_0);
        Term _f_61 = e.mem[_sp_19 + 0];
        Term _f_62 = e.mem[_sp_19 + 1];
        if (term_aux(_d_0) == CID_______Spec_Atom) {
          if (!seq) {
            u64 _t_48 = task_node(e, FID_F3_pexec_j87, WL_CONT, WL_IDX, 2);
            u64 _t_49 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j87, _t_48), 0, 0);
            e.mem[_t_49 + 0] = _f_50;
            e.mem[_t_49 + 1] = _f_61;
            e.mem[_t_49 + 2] = term_pak(CID_______Spec_Atom, 0);
            e.mem[_t_49 + 3] = 0;
            e.mem[_t_48 + 0] = term_tsk(FID_F3_pexec, _t_49);
            u64 _t_50 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j87, _t_48), 1, 0);
            e.mem[_t_50 + 0] = _f_51;
            e.mem[_t_50 + 1] = _f_62;
            e.mem[_t_50 + 2] = term_pak(CID_______Spec_Atom, 0);
            e.mem[_t_50 + 3] = 0;
            e.mem[_t_48 + 1] = term_tsk(FID_F3_pexec, _t_50);
            return term_tsk(FID_F3_pexec_j87, _t_48);
          }
          WL_ROOM(3);
          STK(0) = _f_51;
          STK(1) = _f_62;
          STK(2) = FID_F3_pexec_k87;
          WL_PUSHN(3);
          r0 = _f_50;
          r1 = _f_61;
          r2 = term_pak(CID_______Spec_Atom, 0);
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_F3_pexec);
        } else {
          Term _fb_4[2];
          u64 _sp_20 = ctr_take(e, _d_0, 2, _fb_4);
          Term _f_65 = _fb_4[0];
          Term _f_66 = _fb_4[1];
          spare_free(e, cls_fit(2), _sp_20);
          if (!seq) {
            u64 _t_53 = task_node(e, FID_F3_pexec_j90, WL_CONT, WL_IDX, 2);
            u64 _t_54 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j90, _t_53), 0, 0);
            e.mem[_t_54 + 0] = _f_50;
            e.mem[_t_54 + 1] = _f_61;
            e.mem[_t_54 + 2] = _f_66;
            e.mem[_t_54 + 3] = 0;
            e.mem[_t_53 + 0] = term_tsk(FID_F3_pexec, _t_54);
            u64 _t_55 = task_node(e, FID_F3_pexec, term_tsk(FID_F3_pexec_j90, _t_53), 1, 0);
            e.mem[_t_55 + 0] = _f_51;
            e.mem[_t_55 + 1] = _f_62;
            e.mem[_t_55 + 2] = _f_65;
            e.mem[_t_55 + 3] = 0;
            e.mem[_t_53 + 1] = term_tsk(FID_F3_pexec, _t_55);
            return term_tsk(FID_F3_pexec_j90, _t_53);
          }
          WL_ROOM(4);
          STK(0) = _f_51;
          STK(1) = _f_62;
          STK(2) = _f_65;
          STK(3) = FID_F3_pexec_k90;
          WL_PUSHN(4);
          r0 = _f_50;
          r1 = _f_61;
          r2 = _f_66;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_F3_pexec);
        }
      } else {
        if (term_aux(_d_0) == CID_______Spec_Atom) {
          if (seq) {
            WL_ROOM(2);
            STK(0) = _f_51;
            STK(1) = FID_F3_pexec_k93;
            WL_PUSHN(2);
          } else {
            u64 _t_58 = task_node(e, FID_F3_pexec_k93, WL_CONT, WL_IDX, 1);
            e.mem[_t_58 + 0] = _f_51;
            WL_CONT = term_tsk(FID_F3_pexec_k93, _t_58);
            WL_IDX = 1;
          }
          if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
            u64 _t_59 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_59 + 0] = _f_50;
            e.mem[_t_59 + 1] = term_pak(CID_______Spec_Atom, 0);
            e.mem[_t_59 + 2] = 0;
            return term_tsk(FID_F3_exec, _t_59);
          }
          r0 = _f_50;
          r1 = term_pak(CID_______Spec_Atom, 0);
          r2 = 0;
          WL_JMP(FID_F3_exec);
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
            STK(2) = FID_F3_pexec_k95;
            WL_PUSHN(3);
          } else {
            u64 _t_62 = task_node(e, FID_F3_pexec_k95, WL_CONT, WL_IDX, 1);
            e.mem[_t_62 + 0] = _f_51;
            e.mem[_t_62 + 1] = _f_71;
            WL_CONT = term_tsk(FID_F3_pexec_k95, _t_62);
            WL_IDX = 2;
          }
          if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
            u64 _t_63 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_63 + 0] = _f_50;
            e.mem[_t_63 + 1] = _f_72;
            e.mem[_t_63 + 2] = 0;
            return term_tsk(FID_F3_exec, _t_63);
          }
          r0 = _f_50;
          r1 = _f_72;
          r2 = 0;
          WL_JMP(FID_F3_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_F3_KR) {
      u64 _sp_22 = term_peek(e.mem, _f_0);
      Term _f_75 = e.mem[_sp_22 + 0];
      if (term_aux(_m_0) == CID_F3_PWalk1) {
        u64 _sp_23 = term_peek(e.mem, _m_0);
        Term _f_76 = e.mem[_sp_23 + 0];
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_F3_pexec_k97;
          WL_PUSHN(1);
        } else {
          u64 _t_66 = task_node(e, FID_F3_pexec_k97, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_F3_pexec_k97, _t_66);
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
        WL_AGAIN(FID_F3_pexec);
      } else {
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_F3_pexec_k98;
          WL_PUSHN(1);
        } else {
          u64 _t_67 = task_node(e, FID_F3_pexec_k98, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_F3_pexec_k98, _t_67);
          WL_IDX = 0;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_68 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_68 + 0] = _f_75;
          e.mem[_t_68 + 1] = _d_0;
          e.mem[_t_68 + 2] = 0;
          return term_tsk(FID_F3_exec, _t_68);
        }
        r0 = _f_75;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_KL) {
      u64 _sp_24 = term_peek(e.mem, _f_0);
      Term _f_77 = e.mem[_sp_24 + 0];
      if (term_aux(_m_0) == CID_F3_PWalk1) {
        u64 _sp_25 = term_peek(e.mem, _m_0);
        Term _f_78 = e.mem[_sp_25 + 0];
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_F3_pexec_k99;
          WL_PUSHN(1);
        } else {
          u64 _t_69 = task_node(e, FID_F3_pexec_k99, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_F3_pexec_k99, _t_69);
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
        WL_AGAIN(FID_F3_pexec);
      } else {
        if (seq) {
          WL_ROOM(1);
          STK(0) = FID_F3_pexec_k100;
          WL_PUSHN(1);
        } else {
          u64 _t_70 = task_node(e, FID_F3_pexec_k100, WL_CONT, WL_IDX, 1);
          WL_CONT = term_tsk(FID_F3_pexec_k100, _t_70);
          WL_IDX = 0;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_71 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_71 + 0] = _f_77;
          e.mem[_t_71 + 1] = _d_0;
          e.mem[_t_71 + 2] = 0;
          return term_tsk(FID_F3_exec, _t_71);
        }
        r0 = _f_77;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Sel) {
      u64 _sp_26 = term_peek(e.mem, _f_0);
      Term _f_79 = e.mem[_sp_26 + 0];
      Term _f_80 = e.mem[_sp_26 + 1];
      if (term_aux(_m_0) == CID_F3_PWalk1) {
        u64 _sp_27 = term_peek(e.mem, _m_0);
        Term _f_81 = e.mem[_sp_27 + 0];
        u32 _v_14 = 0;
        Term _o_5[1];
        if (spin_21(e, _o_5, _f_79, _d_0) == 0) {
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
        WL_AGAIN(FID_F3_pexec);
      } else {
        u32 _v_15 = 0;
        Term _o_6[1];
        if (spin_21(e, _o_6, _f_79, _d_0) == 0) {
          return 0;
        }
        _v_15 = (u32)_o_6[0];
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_72 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_72 + 0] = _f_80;
          e.mem[_t_72 + 1] = _d_0;
          e.mem[_t_72 + 2] = _v_15;
          return term_tsk(FID_F3_exec, _t_72);
        }
        r0 = _f_80;
        r1 = _d_0;
        r2 = _v_15;
        WL_JMP(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Tst) {
      u64 _sp_33 = term_peek(e.mem, _f_0);
      Term _f_90 = e.mem[_sp_33 + 0];
      Term _f_91 = e.mem[_sp_33 + 1];
      if (term_aux(_m_0) == CID_F3_PWalk1) {
        u64 _sp_34 = term_peek(e.mem, _m_0);
        Term _f_92 = e.mem[_sp_34 + 0];
        _d_0 = term_keep(e, _d_0, 1);
        if (seq) {
          WL_ROOM(4);
          STK(0) = _f_91;
          STK(1) = _f_92;
          STK(2) = _d_0;
          STK(3) = FID_F3_pexec_k101;
          WL_PUSHN(4);
        } else {
          u64 _t_73 = task_node(e, FID_F3_pexec_k101, WL_CONT, WL_IDX, 1);
          e.mem[_t_73 + 0] = _f_91;
          e.mem[_t_73 + 1] = _f_92;
          e.mem[_t_73 + 2] = _d_0;
          WL_CONT = term_tsk(FID_F3_pexec_k101, _t_73);
          WL_IDX = 3;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_74 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_74 + 0] = _f_90;
          e.mem[_t_74 + 1] = _d_0;
          e.mem[_t_74 + 2] = 0;
          return term_tsk(FID_F3_exec, _t_74);
        }
        r0 = _f_90;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_F3_exec);
      } else {
        _d_0 = term_keep(e, _d_0, 1);
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_91;
          STK(1) = _d_0;
          STK(2) = FID_F3_pexec_k102;
          WL_PUSHN(3);
        } else {
          u64 _t_76 = task_node(e, FID_F3_pexec_k102, WL_CONT, WL_IDX, 1);
          e.mem[_t_76 + 0] = _f_91;
          e.mem[_t_76 + 1] = _d_0;
          WL_CONT = term_tsk(FID_F3_pexec_k102, _t_76);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_77 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_77 + 0] = _f_90;
          e.mem[_t_77 + 1] = _d_0;
          e.mem[_t_77 + 2] = 0;
          return term_tsk(FID_F3_exec, _t_77);
        }
        r0 = _f_90;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Alt) {
      u64 _sp_36 = term_peek(e.mem, _f_0);
      Term _f_98 = e.mem[_sp_36 + 0];
      Term _f_99 = e.mem[_sp_36 + 1];
      if (term_aux(_m_0) == CID_F3_PWalk2) {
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
          WL_AGAIN(FID_F3_pexec);
        } else {
          r0 = _f_99;
          r1 = _f_101;
          r2 = _d_0;
          r3 = 0;
          _f_0 = r0;
          _m_0 = r1;
          _d_0 = r2;
          _c_0 = r3;
          WL_AGAIN(FID_F3_pexec);
        }
      } else {
        if (_c_0 == 1) {
          if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
            u64 _t_79 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_79 + 0] = _f_98;
            e.mem[_t_79 + 1] = _d_0;
            e.mem[_t_79 + 2] = 0;
            return term_tsk(FID_F3_exec, _t_79);
          }
          r0 = _f_98;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_F3_exec);
        } else {
          if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
            u64 _t_80 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_80 + 0] = _f_99;
            e.mem[_t_80 + 1] = _d_0;
            e.mem[_t_80 + 2] = 0;
            return term_tsk(FID_F3_exec, _t_80);
          }
          r0 = _f_99;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_F3_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_F3_Opt) {
      u64 _sp_38 = term_peek(e.mem, _f_0);
      Term _f_102 = e.mem[_sp_38 + 0];
      if (term_aux(_m_0) == CID_F3_PWalk1) {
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
          WL_AGAIN(FID_F3_pexec);
        } else {
          r0 = _d_0;
          WL_RETN(1);
        }
      } else {
        if (_c_0 == 1) {
          if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
            u64 _t_81 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_81 + 0] = _f_102;
            e.mem[_t_81 + 1] = _d_0;
            e.mem[_t_81 + 2] = 0;
            return term_tsk(FID_F3_exec, _t_81);
          }
          r0 = _f_102;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_F3_exec);
        } else {
          r0 = _d_0;
          WL_RETN(1);
        }
      }
    } else if (term_aux(_f_0) == CID_F3_Opn) {
      u64 _sp_40 = term_peek(e.mem, _f_0);
      Term _f_104 = e.mem[_sp_40 + 0];
      if (term_aux(_m_0) == CID_F3_PWalk1) {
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
          WL_AGAIN(FID_F3_pexec);
        }
      } else {
        if (_c_0 == 1) {
          r0 = _d_0;
          WL_RETN(1);
        } else {
          if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
            u64 _t_82 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
            e.mem[_t_82 + 0] = _f_104;
            e.mem[_t_82 + 1] = _d_0;
            e.mem[_t_82 + 2] = 0;
            return term_tsk(FID_F3_exec, _t_82);
          }
          r0 = _f_104;
          r1 = _d_0;
          r2 = 0;
          WL_JMP(FID_F3_exec);
        }
      }
    } else if (term_aux(_f_0) == CID_F3_Rep) {
      u64 _sp_42 = term_peek(e.mem, _f_0);
      Term _f_106 = e.mem[_sp_42 + 0];
      if (term_aux(_m_0) == CID_F3_PWalk1) {
        u64 _sp_43 = term_peek(e.mem, _m_0);
        Term _f_107 = e.mem[_sp_43 + 0];
        if (seq) {
          WL_ROOM(3);
          STK(0) = _f_106;
          STK(1) = _f_107;
          STK(2) = FID_F3_pexec_k103;
          WL_PUSHN(3);
        } else {
          u64 _t_83 = task_node(e, FID_F3_pexec_k103, WL_CONT, WL_IDX, 1);
          e.mem[_t_83 + 0] = _f_106;
          e.mem[_t_83 + 1] = _f_107;
          WL_CONT = term_tsk(FID_F3_pexec_k103, _t_83);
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
        WL_AGAIN(FID_F3_pexec);
      } else {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_106;
          STK(1) = FID_F3_pexec_k104;
          WL_PUSHN(2);
        } else {
          u64 _t_85 = task_node(e, FID_F3_pexec_k104, WL_CONT, WL_IDX, 1);
          e.mem[_t_85 + 0] = _f_106;
          WL_CONT = term_tsk(FID_F3_pexec_k104, _t_85);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
          u64 _t_86 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
          e.mem[_t_86 + 0] = _f_106;
          e.mem[_t_86 + 1] = _d_0;
          e.mem[_t_86 + 2] = 0;
          return term_tsk(FID_F3_exec, _t_86);
        }
        r0 = _f_106;
        r1 = _d_0;
        r2 = 0;
        WL_JMP(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_TwW) {
      u64 _sp_44 = term_peek(e.mem, _f_0);
      Term _f_111 = e.mem[_sp_44 + 0];
      Term _f_112 = e.mem[_sp_44 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_111;
        STK(1) = _f_112;
        STK(2) = FID_F3_pexec_k105;
        WL_PUSHN(3);
      } else {
        u64 _t_88 = task_node(e, FID_F3_pexec_k105, WL_CONT, WL_IDX, 1);
        e.mem[_t_88 + 0] = _f_111;
        e.mem[_t_88 + 1] = _f_112;
        WL_CONT = term_tsk(FID_F3_pexec_k105, _t_88);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
        u64 _t_89 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_89 + 0] = _f_112;
        e.mem[_t_89 + 1] = _d_0;
        e.mem[_t_89 + 2] = 1;
        return term_tsk(FID_F3_exec, _t_89);
      }
      r0 = _f_112;
      r1 = _d_0;
      r2 = 1;
      WL_JMP(FID_F3_exec);
    } else {
      u64 _sp_45 = term_peek(e.mem, _f_0);
      Term _f_115 = e.mem[_sp_45 + 0];
      Term _f_116 = e.mem[_sp_45 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_115;
        STK(1) = _f_116;
        STK(2) = FID_F3_pexec_k106;
        WL_PUSHN(3);
      } else {
        u64 _t_91 = task_node(e, FID_F3_pexec_k106, WL_CONT, WL_IDX, 1);
        e.mem[_t_91 + 0] = _f_115;
        e.mem[_t_91 + 1] = _f_116;
        WL_CONT = term_tsk(FID_F3_pexec_k106, _t_91);
        WL_IDX = 2;
      }
      if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
        u64 _t_92 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
        e.mem[_t_92 + 0] = _f_116;
        e.mem[_t_92 + 1] = _d_0;
        e.mem[_t_92 + 2] = 0;
        return term_tsk(FID_F3_exec, _t_92);
      }
      r0 = _f_116;
      r1 = _d_0;
      r2 = 0;
      WL_JMP(FID_F3_exec);
    }
    WL_SPUN
  }}

  WL_CASE(FID_F3_pexec_k60)
    WL_POPN(2);
    Term _f_11 = STK(0);
    Term _f_12 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_2 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_11;
      e.mem[_t_2 + 1] = _f_12;
      e.mem[_t_2 + 2] = _h_0;
      e.mem[_t_2 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_2);
    }
    r0 = _f_11;
    r1 = _f_12;
    r2 = _h_0;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k61)
    WL_POPN(1);
    Term _f_13 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_5 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_13;
      e.mem[_t_5 + 1] = _h_1;
      e.mem[_t_5 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_5);
    }
    r0 = _f_13;
    r1 = _h_1;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k62)
    WL_POPN(3);
    Term _f_18 = STK(0);
    Term _f_19 = STK(1);
    Term _d_2 = STK(2);
    Term _h_2 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_2;
      STK(1) = FID_F3_pexec_k63;
      WL_PUSHN(2);
    } else {
      u64 _t_7 = task_node(e, FID_F3_pexec_k63, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _h_2;
      WL_CONT = term_tsk(FID_F3_pexec_k63, _t_7);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_8 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_18;
      e.mem[_t_8 + 1] = _f_19;
      e.mem[_t_8 + 2] = _d_2;
      e.mem[_t_8 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_8);
    }
    r0 = _f_18;
    r1 = _f_19;
    r2 = _d_2;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k63)
    WL_POPN(1);
    Term _h_4 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_4);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_3);
    r0 = term_ctr(CID_______Spec_Pair, _nd_0);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k64)
    Term _f_22 = STK(-3);
    Term _f_23 = STK(-2);
    Term _d_3 = STK(-1);
    Term _u_0 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_0;
    STK(1) = FID_F3_pexec_k65;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_12 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_22;
      e.mem[_t_12 + 1] = _f_23;
      e.mem[_t_12 + 2] = _d_3;
      e.mem[_t_12 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_12);
    }
    r0 = _f_22;
    r1 = _f_23;
    r2 = _d_3;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k65)
    WL_POPN(4);
    Term _u_1 = STK(3);
    Term _v_4 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec_j64)) {
      u64 _t_13 = task_node(e, FID_F3_pexec_j64, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _u_1;
      e.mem[_t_13 + 1] = _v_4;
      return term_tsk(FID_F3_pexec_j64, _t_13);
    }
    r0 = _u_1;
    r1 = _v_4;
    WL_JMP(FID_F3_pexec_j64);
  }}

  WL_CASE(FID_F3_pexec_j64)
    Term _u_2 = r0;
    Term _v_5 = r1;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _u_2);
    e.mem[_nd_1 + 1] = rfc_seal(e, _v_5);
    r0 = term_ctr(CID_______Spec_Pair, _nd_1);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k67)
    WL_POPN(2);
    Term _f_24 = STK(0);
    Term _d_4 = STK(1);
    Term _h_5 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_5;
      STK(1) = FID_F3_pexec_k68;
      WL_PUSHN(2);
    } else {
      u64 _t_16 = task_node(e, FID_F3_pexec_k68, WL_CONT, WL_IDX, 1);
      e.mem[_t_16 + 0] = _h_5;
      WL_CONT = term_tsk(FID_F3_pexec_k68, _t_16);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_17 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = _f_24;
      e.mem[_t_17 + 1] = _d_4;
      e.mem[_t_17 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_17);
    }
    r0 = _f_24;
    r1 = _d_4;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k68)
    WL_POPN(1);
    Term _h_7 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_7);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_6);
    r0 = term_ctr(CID_______Spec_Pair, _nd_2);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k69)
    WL_POPN(2);
    Term _f_29 = STK(0);
    Term _f_30 = STK(1);
    Term _h_8 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_8;
      STK(1) = FID_F3_pexec_k70;
      WL_PUSHN(2);
    } else {
      u64 _t_19 = task_node(e, FID_F3_pexec_k70, WL_CONT, WL_IDX, 1);
      e.mem[_t_19 + 0] = _h_8;
      WL_CONT = term_tsk(FID_F3_pexec_k70, _t_19);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_20 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _f_29;
      e.mem[_t_20 + 1] = _f_30;
      e.mem[_t_20 + 2] = term_pak(CID_______Spec_Atom, 0);
      e.mem[_t_20 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_20);
    }
    r0 = _f_29;
    r1 = _f_30;
    r2 = term_pak(CID_______Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k70)
    WL_POPN(1);
    Term _h_10 = STK(0);
    Term _h_9 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _h_10);
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_9);
    r0 = term_ctr(CID_______Spec_Pair, _nd_3);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k71)
    WL_POPN(3);
    Term _f_33 = STK(0);
    Term _f_34 = STK(1);
    Term _f_35 = STK(2);
    Term _h_11 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_11;
      STK(1) = FID_F3_pexec_k72;
      WL_PUSHN(2);
    } else {
      u64 _t_22 = task_node(e, FID_F3_pexec_k72, WL_CONT, WL_IDX, 1);
      e.mem[_t_22 + 0] = _h_11;
      WL_CONT = term_tsk(FID_F3_pexec_k72, _t_22);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_23 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_23 + 0] = _f_33;
      e.mem[_t_23 + 1] = _f_34;
      e.mem[_t_23 + 2] = _f_35;
      e.mem[_t_23 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_23);
    }
    r0 = _f_33;
    r1 = _f_34;
    r2 = _f_35;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k72)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = rfc_seal(e, _h_13);
    e.mem[_nd_4 + 1] = rfc_seal(e, _h_12);
    r0 = term_ctr(CID_______Spec_Pair, _nd_4);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k73)
    Term _f_38 = STK(-2);
    Term _f_39 = STK(-1);
    Term _u_3 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_3;
    STK(1) = FID_F3_pexec_k74;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_27 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_27 + 0] = _f_38;
      e.mem[_t_27 + 1] = _f_39;
      e.mem[_t_27 + 2] = term_pak(CID_______Spec_Atom, 0);
      e.mem[_t_27 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_27);
    }
    r0 = _f_38;
    r1 = _f_39;
    r2 = term_pak(CID_______Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k74)
    WL_POPN(3);
    Term _u_4 = STK(2);
    Term _v_6 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec_j73)) {
      u64 _t_28 = task_node(e, FID_F3_pexec_j73, WL_CONT, WL_IDX, 0);
      e.mem[_t_28 + 0] = _u_4;
      e.mem[_t_28 + 1] = _v_6;
      return term_tsk(FID_F3_pexec_j73, _t_28);
    }
    r0 = _u_4;
    r1 = _v_6;
    WL_JMP(FID_F3_pexec_j73);
  }}

  WL_CASE(FID_F3_pexec_j73)
    Term _u_5 = r0;
    Term _v_7 = r1;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = rfc_seal(e, _u_5);
    e.mem[_nd_5 + 1] = rfc_seal(e, _v_7);
    r0 = term_ctr(CID_______Spec_Pair, _nd_5);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k76)
    Term _f_42 = STK(-3);
    Term _f_43 = STK(-2);
    Term _f_44 = STK(-1);
    Term _u_6 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_6;
    STK(1) = FID_F3_pexec_k77;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_32 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_32 + 0] = _f_42;
      e.mem[_t_32 + 1] = _f_43;
      e.mem[_t_32 + 2] = _f_44;
      e.mem[_t_32 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_32);
    }
    r0 = _f_42;
    r1 = _f_43;
    r2 = _f_44;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k77)
    WL_POPN(4);
    Term _u_7 = STK(3);
    Term _v_8 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec_j76)) {
      u64 _t_33 = task_node(e, FID_F3_pexec_j76, WL_CONT, WL_IDX, 0);
      e.mem[_t_33 + 0] = _u_7;
      e.mem[_t_33 + 1] = _v_8;
      return term_tsk(FID_F3_pexec_j76, _t_33);
    }
    r0 = _u_7;
    r1 = _v_8;
    WL_JMP(FID_F3_pexec_j76);
  }}

  WL_CASE(FID_F3_pexec_j76)
    Term _u_8 = r0;
    Term _v_9 = r1;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = rfc_seal(e, _u_8);
    e.mem[_nd_6 + 1] = rfc_seal(e, _v_9);
    r0 = term_ctr(CID_______Spec_Pair, _nd_6);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k79)
    WL_POPN(1);
    Term _f_45 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_14;
      STK(1) = FID_F3_pexec_k80;
      WL_PUSHN(2);
    } else {
      u64 _t_36 = task_node(e, FID_F3_pexec_k80, WL_CONT, WL_IDX, 1);
      e.mem[_t_36 + 0] = _h_14;
      WL_CONT = term_tsk(FID_F3_pexec_k80, _t_36);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_37 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_37 + 0] = _f_45;
      e.mem[_t_37 + 1] = term_pak(CID_______Spec_Atom, 0);
      e.mem[_t_37 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_37);
    }
    r0 = _f_45;
    r1 = term_pak(CID_______Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k80)
    WL_POPN(1);
    Term _h_16 = STK(0);
    Term _h_15 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_7 + 0] = rfc_seal(e, _h_16);
    e.mem[_nd_7 + 1] = rfc_seal(e, _h_15);
    r0 = term_ctr(CID_______Spec_Pair, _nd_7);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k81)
    WL_POPN(2);
    Term _f_48 = STK(0);
    Term _f_49 = STK(1);
    Term _h_17 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_17;
      STK(1) = FID_F3_pexec_k82;
      WL_PUSHN(2);
    } else {
      u64 _t_40 = task_node(e, FID_F3_pexec_k82, WL_CONT, WL_IDX, 1);
      e.mem[_t_40 + 0] = _h_17;
      WL_CONT = term_tsk(FID_F3_pexec_k82, _t_40);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_41 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_41 + 0] = _f_48;
      e.mem[_t_41 + 1] = _f_49;
      e.mem[_t_41 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_41);
    }
    r0 = _f_48;
    r1 = _f_49;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k82)
    WL_POPN(1);
    Term _h_19 = STK(0);
    Term _h_18 = r0;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_8 + 0] = rfc_seal(e, _h_19);
    e.mem[_nd_8 + 1] = rfc_seal(e, _h_18);
    r0 = term_ctr(CID_______Spec_Pair, _nd_8);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k83)
    WL_POPN(2);
    Term _f_54 = STK(0);
    Term _f_55 = STK(1);
    Term _h_20 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_20;
      STK(1) = FID_F3_pexec_k84;
      WL_PUSHN(2);
    } else {
      u64 _t_43 = task_node(e, FID_F3_pexec_k84, WL_CONT, WL_IDX, 1);
      e.mem[_t_43 + 0] = _h_20;
      WL_CONT = term_tsk(FID_F3_pexec_k84, _t_43);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_44 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_44 + 0] = _f_54;
      e.mem[_t_44 + 1] = _f_55;
      e.mem[_t_44 + 2] = term_pak(CID_______Spec_Atom, 0);
      e.mem[_t_44 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_44);
    }
    r0 = _f_54;
    r1 = _f_55;
    r2 = term_pak(CID_______Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k84)
    WL_POPN(1);
    Term _h_22 = STK(0);
    Term _h_21 = r0;
    WL_OPEN
    u64 _nd_9 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_9 + 0] = rfc_seal(e, _h_22);
    e.mem[_nd_9 + 1] = rfc_seal(e, _h_21);
    r0 = term_ctr(CID_______Spec_Pair, _nd_9);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k85)
    WL_POPN(3);
    Term _f_58 = STK(0);
    Term _f_59 = STK(1);
    Term _f_60 = STK(2);
    Term _h_23 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_23;
      STK(1) = FID_F3_pexec_k86;
      WL_PUSHN(2);
    } else {
      u64 _t_46 = task_node(e, FID_F3_pexec_k86, WL_CONT, WL_IDX, 1);
      e.mem[_t_46 + 0] = _h_23;
      WL_CONT = term_tsk(FID_F3_pexec_k86, _t_46);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_47 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_47 + 0] = _f_58;
      e.mem[_t_47 + 1] = _f_59;
      e.mem[_t_47 + 2] = _f_60;
      e.mem[_t_47 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_47);
    }
    r0 = _f_58;
    r1 = _f_59;
    r2 = _f_60;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k86)
    WL_POPN(1);
    Term _h_25 = STK(0);
    Term _h_24 = r0;
    WL_OPEN
    u64 _nd_10 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_10 + 0] = rfc_seal(e, _h_25);
    e.mem[_nd_10 + 1] = rfc_seal(e, _h_24);
    r0 = term_ctr(CID_______Spec_Pair, _nd_10);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k87)
    Term _f_63 = STK(-2);
    Term _f_64 = STK(-1);
    Term _u_9 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_9;
    STK(1) = FID_F3_pexec_k88;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_51 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_51 + 0] = _f_63;
      e.mem[_t_51 + 1] = _f_64;
      e.mem[_t_51 + 2] = term_pak(CID_______Spec_Atom, 0);
      e.mem[_t_51 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_51);
    }
    r0 = _f_63;
    r1 = _f_64;
    r2 = term_pak(CID_______Spec_Atom, 0);
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k88)
    WL_POPN(3);
    Term _u_10 = STK(2);
    Term _v_10 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec_j87)) {
      u64 _t_52 = task_node(e, FID_F3_pexec_j87, WL_CONT, WL_IDX, 0);
      e.mem[_t_52 + 0] = _u_10;
      e.mem[_t_52 + 1] = _v_10;
      return term_tsk(FID_F3_pexec_j87, _t_52);
    }
    r0 = _u_10;
    r1 = _v_10;
    WL_JMP(FID_F3_pexec_j87);
  }}

  WL_CASE(FID_F3_pexec_j87)
    Term _u_11 = r0;
    Term _v_11 = r1;
    WL_OPEN
    u64 _nd_11 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_11 + 0] = rfc_seal(e, _u_11);
    e.mem[_nd_11 + 1] = rfc_seal(e, _v_11);
    r0 = term_ctr(CID_______Spec_Pair, _nd_11);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k90)
    Term _f_67 = STK(-3);
    Term _f_68 = STK(-2);
    Term _f_69 = STK(-1);
    Term _u_12 = r0;
    WL_OPEN
    WL_ROOM(2);
    STK(0) = _u_12;
    STK(1) = FID_F3_pexec_k91;
    WL_PUSHN(2);
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_56 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_56 + 0] = _f_67;
      e.mem[_t_56 + 1] = _f_68;
      e.mem[_t_56 + 2] = _f_69;
      e.mem[_t_56 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_56);
    }
    r0 = _f_67;
    r1 = _f_68;
    r2 = _f_69;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k91)
    WL_POPN(4);
    Term _u_13 = STK(3);
    Term _v_12 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec_j90)) {
      u64 _t_57 = task_node(e, FID_F3_pexec_j90, WL_CONT, WL_IDX, 0);
      e.mem[_t_57 + 0] = _u_13;
      e.mem[_t_57 + 1] = _v_12;
      return term_tsk(FID_F3_pexec_j90, _t_57);
    }
    r0 = _u_13;
    r1 = _v_12;
    WL_JMP(FID_F3_pexec_j90);
  }}

  WL_CASE(FID_F3_pexec_j90)
    Term _u_14 = r0;
    Term _v_13 = r1;
    WL_OPEN
    u64 _nd_12 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_12 + 0] = rfc_seal(e, _u_14);
    e.mem[_nd_12 + 1] = rfc_seal(e, _v_13);
    r0 = term_ctr(CID_______Spec_Pair, _nd_12);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k93)
    WL_POPN(1);
    Term _f_70 = STK(0);
    Term _h_26 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_26;
      STK(1) = FID_F3_pexec_k94;
      WL_PUSHN(2);
    } else {
      u64 _t_60 = task_node(e, FID_F3_pexec_k94, WL_CONT, WL_IDX, 1);
      e.mem[_t_60 + 0] = _h_26;
      WL_CONT = term_tsk(FID_F3_pexec_k94, _t_60);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_61 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_61 + 0] = _f_70;
      e.mem[_t_61 + 1] = term_pak(CID_______Spec_Atom, 0);
      e.mem[_t_61 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_61);
    }
    r0 = _f_70;
    r1 = term_pak(CID_______Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k94)
    WL_POPN(1);
    Term _h_28 = STK(0);
    Term _h_27 = r0;
    WL_OPEN
    u64 _nd_13 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_13 + 0] = rfc_seal(e, _h_28);
    e.mem[_nd_13 + 1] = rfc_seal(e, _h_27);
    r0 = term_ctr(CID_______Spec_Pair, _nd_13);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k95)
    WL_POPN(2);
    Term _f_73 = STK(0);
    Term _f_74 = STK(1);
    Term _h_29 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_29;
      STK(1) = FID_F3_pexec_k96;
      WL_PUSHN(2);
    } else {
      u64 _t_64 = task_node(e, FID_F3_pexec_k96, WL_CONT, WL_IDX, 1);
      e.mem[_t_64 + 0] = _h_29;
      WL_CONT = term_tsk(FID_F3_pexec_k96, _t_64);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_65 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_65 + 0] = _f_73;
      e.mem[_t_65 + 1] = _f_74;
      e.mem[_t_65 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_65);
    }
    r0 = _f_73;
    r1 = _f_74;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k96)
    WL_POPN(1);
    Term _h_31 = STK(0);
    Term _h_30 = r0;
    WL_OPEN
    u64 _nd_14 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_14 + 0] = rfc_seal(e, _h_31);
    e.mem[_nd_14 + 1] = rfc_seal(e, _h_30);
    r0 = term_ctr(CID_______Spec_Pair, _nd_14);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k97)
    Term _h_32 = r0;
    WL_OPEN
    u64 _nd_15 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_15 + 0] = rfc_seal(e, _h_32);
    e.mem[_nd_15 + 1] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    r0 = term_ctr(CID_______Spec_Pair, _nd_15);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k98)
    Term _h_33 = r0;
    WL_OPEN
    u64 _nd_16 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_16 + 0] = rfc_seal(e, _h_33);
    e.mem[_nd_16 + 1] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    r0 = term_ctr(CID_______Spec_Pair, _nd_16);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k99)
    Term _h_34 = r0;
    WL_OPEN
    u64 _nd_17 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_17 + 0] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    e.mem[_nd_17 + 1] = rfc_seal(e, _h_34);
    r0 = term_ctr(CID_______Spec_Pair, _nd_17);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k100)
    Term _h_35 = r0;
    WL_OPEN
    u64 _nd_18 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_18 + 0] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    e.mem[_nd_18 + 1] = rfc_seal(e, _h_35);
    r0 = term_ctr(CID_______Spec_Pair, _nd_18);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_pexec_k101)
    WL_POPN(3);
    Term _f_93 = STK(0);
    Term _f_94 = STK(1);
    Term _d_6 = STK(2);
    Term _h_36 = r0;
    WL_OPEN
    u32 _v_16 = 0;
    Term _o_7[1];
    if (spin_22(e, _o_7, _h_36) == 0) {
      return 0;
    }
    _v_16 = (u32)_o_7[0];
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_75 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_75 + 0] = _f_93;
      e.mem[_t_75 + 1] = _f_94;
      e.mem[_t_75 + 2] = _d_6;
      e.mem[_t_75 + 3] = _v_16;
      return term_tsk(FID_F3_pexec, _t_75);
    }
    r0 = _f_93;
    r1 = _f_94;
    r2 = _d_6;
    r3 = _v_16;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k102)
    WL_POPN(2);
    Term _f_97 = STK(0);
    Term _d_8 = STK(1);
    Term _h_37 = r0;
    WL_OPEN
    u32 _v_17 = 0;
    Term _o_8[1];
    if (spin_22(e, _o_8, _h_37) == 0) {
      return 0;
    }
    _v_17 = (u32)_o_8[0];
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_78 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_78 + 0] = _f_97;
      e.mem[_t_78 + 1] = _d_8;
      e.mem[_t_78 + 2] = _v_17;
      return term_tsk(FID_F3_exec, _t_78);
    }
    r0 = _f_97;
    r1 = _d_8;
    r2 = _v_17;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k103)
    WL_POPN(2);
    Term _f_108 = STK(0);
    Term _f_109 = STK(1);
    Term _h_38 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_84 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_84 + 0] = _f_108;
      e.mem[_t_84 + 1] = _f_109;
      e.mem[_t_84 + 2] = _h_38;
      e.mem[_t_84 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_84);
    }
    r0 = _f_108;
    r1 = _f_109;
    r2 = _h_38;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pexec_k104)
    WL_POPN(1);
    Term _f_110 = STK(0);
    Term _h_39 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_87 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_87 + 0] = _f_110;
      e.mem[_t_87 + 1] = _h_39;
      e.mem[_t_87 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_87);
    }
    r0 = _f_110;
    r1 = _h_39;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k105)
    WL_POPN(2);
    Term _f_113 = STK(0);
    Term _f_114 = STK(1);
    Term _d1_0 = r0;
    WL_OPEN
    u32 _v_18 = 0;
    Term _o_9[1];
    if (spin_21(e, _o_9, _f_113, _d1_0) == 0) {
      return 0;
    }
    _v_18 = (u32)_o_9[0];
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_90 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_90 + 0] = _f_114;
      e.mem[_t_90 + 1] = _d1_0;
      e.mem[_t_90 + 2] = _v_18;
      return term_tsk(FID_F3_exec, _t_90);
    }
    r0 = _f_114;
    r1 = _d1_0;
    r2 = _v_18;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_pexec_k106)
    WL_POPN(2);
    Term _f_117 = STK(0);
    Term _f_118 = STK(1);
    Term _d1_1 = r0;
    WL_OPEN
    u32 _v_19 = 0;
    Term _o_10[1];
    if (spin_21(e, _o_10, _f_117, _d1_1) == 0) {
      return 0;
    }
    _v_19 = (u32)_o_10[0];
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_93 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_93 + 0] = _f_118;
      e.mem[_t_93 + 1] = _d1_1;
      e.mem[_t_93 + 2] = _v_19;
      return term_tsk(FID_F3_exec, _t_93);
    }
    r0 = _f_118;
    r1 = _d1_1;
    r2 = _v_19;
    WL_JMP(FID_F3_exec);
  }}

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

  WL_CASE(FID_F3_exec)
    Term _f_0 = r0;
    Term _d_0 = r1;
    u32 _c_0 = r2;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_F3_Zap) {
      term_sink(e, _d_0);
      r0 = term_pak(CID_______Spec_Atom, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_F3_Get) {
      u64 _sp_0 = term_peek(e.mem, _f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _o_0[1];
      if (spin_20(e, _o_0, _f_1, _d_0) == 0) {
        return 0;
      }
      r0 = _o_0[0];
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_F3_On) {
      u64 _sp_1 = term_peek(e.mem, _f_0);
      Term _f_2 = e.mem[_sp_1 + 0];
      Term _f_3 = e.mem[_sp_1 + 1];
      Term _v_0 = 0;
      Term _o_1[1];
      if (spin_20(e, _o_1, _f_2, _d_0) == 0) {
        return 0;
      }
      _v_0 = _o_1[0];
      r0 = _f_3;
      r1 = _v_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else if (term_aux(_f_0) == CID_F3_Seq) {
      u64 _sp_2 = term_peek(e.mem, _f_0);
      Term _f_4 = e.mem[_sp_2 + 0];
      Term _f_5 = e.mem[_sp_2 + 1];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_F3_exec_k114;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_F3_exec_k114, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_5;
        WL_CONT = term_tsk(FID_F3_exec_k114, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_4;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else if (term_aux(_f_0) == CID_F3_Dup) {
      u64 _sp_3 = term_peek(e.mem, _f_0);
      Term _f_7 = e.mem[_sp_3 + 0];
      Term _f_8 = e.mem[_sp_3 + 1];
      _d_0 = term_keep(e, _d_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_8;
        STK(1) = _d_0;
        STK(2) = FID_F3_exec_k115;
        WL_PUSHN(3);
      } else {
        u64 _t_2 = task_node(e, FID_F3_exec_k115, WL_CONT, WL_IDX, 1);
        e.mem[_t_2 + 0] = _f_8;
        e.mem[_t_2 + 1] = _d_0;
        WL_CONT = term_tsk(FID_F3_exec_k115, _t_2);
        WL_IDX = 2;
      }
      r0 = _f_7;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else if (term_aux(_f_0) == CID_F3_Par) {
      u64 _sp_4 = term_peek(e.mem, _f_0);
      Term _f_10 = e.mem[_sp_4 + 0];
      Term _f_11 = e.mem[_sp_4 + 1];
      if (term_aux(_d_0) == CID_______Spec_Atom) {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_11;
          STK(1) = FID_F3_exec_k117;
          WL_PUSHN(2);
        } else {
          u64 _t_5 = task_node(e, FID_F3_exec_k117, WL_CONT, WL_IDX, 1);
          e.mem[_t_5 + 0] = _f_11;
          WL_CONT = term_tsk(FID_F3_exec_k117, _t_5);
          WL_IDX = 1;
        }
        r0 = _f_10;
        r1 = term_pak(CID_______Spec_Atom, 0);
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_F3_exec);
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
          STK(2) = FID_F3_exec_k119;
          WL_PUSHN(3);
        } else {
          u64 _t_8 = task_node(e, FID_F3_exec_k119, WL_CONT, WL_IDX, 1);
          e.mem[_t_8 + 0] = _f_11;
          e.mem[_t_8 + 1] = _f_14;
          WL_CONT = term_tsk(FID_F3_exec_k119, _t_8);
          WL_IDX = 2;
        }
        r0 = _f_10;
        r1 = _f_13;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Swp) {
      u64 _sp_6 = term_peek(e.mem, _f_0);
      Term _f_17 = e.mem[_sp_6 + 0];
      Term _f_18 = e.mem[_sp_6 + 1];
      if (term_aux(_d_0) == CID_______Spec_Atom) {
        if (seq) {
          WL_ROOM(2);
          STK(0) = _f_18;
          STK(1) = FID_F3_exec_k121;
          WL_PUSHN(2);
        } else {
          u64 _t_11 = task_node(e, FID_F3_exec_k121, WL_CONT, WL_IDX, 1);
          e.mem[_t_11 + 0] = _f_18;
          WL_CONT = term_tsk(FID_F3_exec_k121, _t_11);
          WL_IDX = 1;
        }
        r0 = _f_17;
        r1 = term_pak(CID_______Spec_Atom, 0);
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_F3_exec);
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
          STK(2) = FID_F3_exec_k123;
          WL_PUSHN(3);
        } else {
          u64 _t_14 = task_node(e, FID_F3_exec_k123, WL_CONT, WL_IDX, 1);
          e.mem[_t_14 + 0] = _f_18;
          e.mem[_t_14 + 1] = _f_20;
          WL_CONT = term_tsk(FID_F3_exec_k123, _t_14);
          WL_IDX = 2;
        }
        r0 = _f_17;
        r1 = _f_21;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_KR) {
      u64 _sp_8 = term_peek(e.mem, _f_0);
      Term _f_24 = e.mem[_sp_8 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_exec_k125;
        WL_PUSHN(1);
      } else {
        u64 _t_17 = task_node(e, FID_F3_exec_k125, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_exec_k125, _t_17);
        WL_IDX = 0;
      }
      r0 = _f_24;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else if (term_aux(_f_0) == CID_F3_KL) {
      u64 _sp_9 = term_peek(e.mem, _f_0);
      Term _f_25 = e.mem[_sp_9 + 0];
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_exec_k126;
        WL_PUSHN(1);
      } else {
        u64 _t_18 = task_node(e, FID_F3_exec_k126, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_exec_k126, _t_18);
        WL_IDX = 0;
      }
      r0 = _f_25;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else if (term_aux(_f_0) == CID_F3_Sel) {
      u64 _sp_10 = term_peek(e.mem, _f_0);
      Term _f_26 = e.mem[_sp_10 + 0];
      Term _f_27 = e.mem[_sp_10 + 1];
      u32 _v_1 = 0;
      Term _o_2[1];
      if (spin_21(e, _o_2, _f_26, _d_0) == 0) {
        return 0;
      }
      _v_1 = (u32)_o_2[0];
      r0 = _f_27;
      r1 = _d_0;
      r2 = _v_1;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else if (term_aux(_f_0) == CID_F3_Tst) {
      u64 _sp_11 = term_peek(e.mem, _f_0);
      Term _f_28 = e.mem[_sp_11 + 0];
      Term _f_29 = e.mem[_sp_11 + 1];
      _d_0 = term_keep(e, _d_0, 1);
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_29;
        STK(1) = _d_0;
        STK(2) = FID_F3_exec_k127;
        WL_PUSHN(3);
      } else {
        u64 _t_19 = task_node(e, FID_F3_exec_k127, WL_CONT, WL_IDX, 1);
        e.mem[_t_19 + 0] = _f_29;
        e.mem[_t_19 + 1] = _d_0;
        WL_CONT = term_tsk(FID_F3_exec_k127, _t_19);
        WL_IDX = 2;
      }
      r0 = _f_28;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else if (term_aux(_f_0) == CID_F3_Alt) {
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
        WL_AGAIN(FID_F3_exec);
      } else {
        r0 = _f_32;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Opt) {
      u64 _sp_13 = term_peek(e.mem, _f_0);
      Term _f_33 = e.mem[_sp_13 + 0];
      if (_c_0 == 1) {
        r0 = _f_33;
        r1 = _d_0;
        r2 = 0;
        _f_0 = r0;
        _d_0 = r1;
        _c_0 = r2;
        WL_AGAIN(FID_F3_exec);
      } else {
        r0 = _d_0;
        WL_RETN(1);
      }
    } else if (term_aux(_f_0) == CID_F3_Opn) {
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
        WL_AGAIN(FID_F3_exec);
      }
    } else if (term_aux(_f_0) == CID_F3_Rep) {
      u64 _sp_15 = term_peek(e.mem, _f_0);
      Term _f_35 = e.mem[_sp_15 + 0];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_35;
        STK(1) = FID_F3_exec_k128;
        WL_PUSHN(2);
      } else {
        u64 _t_21 = task_node(e, FID_F3_exec_k128, WL_CONT, WL_IDX, 1);
        e.mem[_t_21 + 0] = _f_35;
        WL_CONT = term_tsk(FID_F3_exec_k128, _t_21);
        WL_IDX = 1;
      }
      r0 = _f_35;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else if (term_aux(_f_0) == CID_F3_TwW) {
      u64 _sp_16 = term_peek(e.mem, _f_0);
      Term _f_37 = e.mem[_sp_16 + 0];
      Term _f_38 = e.mem[_sp_16 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_37;
        STK(1) = _f_38;
        STK(2) = FID_F3_exec_k129;
        WL_PUSHN(3);
      } else {
        u64 _t_23 = task_node(e, FID_F3_exec_k129, WL_CONT, WL_IDX, 1);
        e.mem[_t_23 + 0] = _f_37;
        e.mem[_t_23 + 1] = _f_38;
        WL_CONT = term_tsk(FID_F3_exec_k129, _t_23);
        WL_IDX = 2;
      }
      r0 = _f_38;
      r1 = _d_0;
      r2 = 1;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    } else {
      u64 _sp_17 = term_peek(e.mem, _f_0);
      Term _f_41 = e.mem[_sp_17 + 0];
      Term _f_42 = e.mem[_sp_17 + 1];
      if (seq) {
        WL_ROOM(3);
        STK(0) = _f_41;
        STK(1) = _f_42;
        STK(2) = FID_F3_exec_k130;
        WL_PUSHN(3);
      } else {
        u64 _t_25 = task_node(e, FID_F3_exec_k130, WL_CONT, WL_IDX, 1);
        e.mem[_t_25 + 0] = _f_41;
        e.mem[_t_25 + 1] = _f_42;
        WL_CONT = term_tsk(FID_F3_exec_k130, _t_25);
        WL_IDX = 2;
      }
      r0 = _f_42;
      r1 = _d_0;
      r2 = 0;
      _f_0 = r0;
      _d_0 = r1;
      _c_0 = r2;
      WL_AGAIN(FID_F3_exec);
    }
    WL_SPUN
  }}

  WL_CASE(FID_F3_exec_k114)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_1 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _f_6;
      e.mem[_t_1 + 1] = _h_0;
      e.mem[_t_1 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_1);
    }
    r0 = _f_6;
    r1 = _h_0;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k115)
    WL_POPN(2);
    Term _f_9 = STK(0);
    Term _d_1 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_1;
      STK(1) = FID_F3_exec_k116;
      WL_PUSHN(2);
    } else {
      u64 _t_3 = task_node(e, FID_F3_exec_k116, WL_CONT, WL_IDX, 1);
      e.mem[_t_3 + 0] = _h_1;
      WL_CONT = term_tsk(FID_F3_exec_k116, _t_3);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_4 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_4 + 0] = _f_9;
      e.mem[_t_4 + 1] = _d_1;
      e.mem[_t_4 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_4);
    }
    r0 = _f_9;
    r1 = _d_1;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k116)
    WL_POPN(1);
    Term _h_3 = STK(0);
    Term _h_2 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_3);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_2);
    r0 = term_ctr(CID_______Spec_Pair, _nd_0);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_exec_k117)
    WL_POPN(1);
    Term _f_12 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_4;
      STK(1) = FID_F3_exec_k118;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_F3_exec_k118, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_4;
      WL_CONT = term_tsk(FID_F3_exec_k118, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_7 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _f_12;
      e.mem[_t_7 + 1] = term_pak(CID_______Spec_Atom, 0);
      e.mem[_t_7 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_7);
    }
    r0 = _f_12;
    r1 = term_pak(CID_______Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k118)
    WL_POPN(1);
    Term _h_6 = STK(0);
    Term _h_5 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _h_6);
    e.mem[_nd_1 + 1] = rfc_seal(e, _h_5);
    r0 = term_ctr(CID_______Spec_Pair, _nd_1);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_exec_k119)
    WL_POPN(2);
    Term _f_15 = STK(0);
    Term _f_16 = STK(1);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_7;
      STK(1) = FID_F3_exec_k120;
      WL_PUSHN(2);
    } else {
      u64 _t_9 = task_node(e, FID_F3_exec_k120, WL_CONT, WL_IDX, 1);
      e.mem[_t_9 + 0] = _h_7;
      WL_CONT = term_tsk(FID_F3_exec_k120, _t_9);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_10 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_10 + 0] = _f_15;
      e.mem[_t_10 + 1] = _f_16;
      e.mem[_t_10 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_10);
    }
    r0 = _f_15;
    r1 = _f_16;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k120)
    WL_POPN(1);
    Term _h_9 = STK(0);
    Term _h_8 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _h_9);
    e.mem[_nd_2 + 1] = rfc_seal(e, _h_8);
    r0 = term_ctr(CID_______Spec_Pair, _nd_2);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_exec_k121)
    WL_POPN(1);
    Term _f_19 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_10;
      STK(1) = FID_F3_exec_k122;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_F3_exec_k122, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _h_10;
      WL_CONT = term_tsk(FID_F3_exec_k122, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_13 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = _f_19;
      e.mem[_t_13 + 1] = term_pak(CID_______Spec_Atom, 0);
      e.mem[_t_13 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_13);
    }
    r0 = _f_19;
    r1 = term_pak(CID_______Spec_Atom, 0);
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k122)
    WL_POPN(1);
    Term _h_12 = STK(0);
    Term _h_11 = r0;
    WL_OPEN
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _h_12);
    e.mem[_nd_3 + 1] = rfc_seal(e, _h_11);
    r0 = term_ctr(CID_______Spec_Pair, _nd_3);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_exec_k123)
    WL_POPN(2);
    Term _f_22 = STK(0);
    Term _f_23 = STK(1);
    Term _h_13 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_13;
      STK(1) = FID_F3_exec_k124;
      WL_PUSHN(2);
    } else {
      u64 _t_15 = task_node(e, FID_F3_exec_k124, WL_CONT, WL_IDX, 1);
      e.mem[_t_15 + 0] = _h_13;
      WL_CONT = term_tsk(FID_F3_exec_k124, _t_15);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_16 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_16 + 0] = _f_22;
      e.mem[_t_16 + 1] = _f_23;
      e.mem[_t_16 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_16);
    }
    r0 = _f_22;
    r1 = _f_23;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k124)
    WL_POPN(1);
    Term _h_15 = STK(0);
    Term _h_14 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = rfc_seal(e, _h_15);
    e.mem[_nd_4 + 1] = rfc_seal(e, _h_14);
    r0 = term_ctr(CID_______Spec_Pair, _nd_4);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_exec_k125)
    Term _h_16 = r0;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = rfc_seal(e, _h_16);
    e.mem[_nd_5 + 1] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    r0 = term_ctr(CID_______Spec_Pair, _nd_5);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_exec_k126)
    Term _h_17 = r0;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    e.mem[_nd_6 + 1] = rfc_seal(e, _h_17);
    r0 = term_ctr(CID_______Spec_Pair, _nd_6);
    WL_RETN(1);
  }}

  WL_CASE(FID_F3_exec_k127)
    WL_POPN(2);
    Term _f_30 = STK(0);
    Term _d_2 = STK(1);
    Term _h_18 = r0;
    WL_OPEN
    u32 _v_2 = 0;
    Term _o_3[1];
    if (spin_22(e, _o_3, _h_18) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_3[0];
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_20 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_20 + 0] = _f_30;
      e.mem[_t_20 + 1] = _d_2;
      e.mem[_t_20 + 2] = _v_2;
      return term_tsk(FID_F3_exec, _t_20);
    }
    r0 = _f_30;
    r1 = _d_2;
    r2 = _v_2;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k128)
    WL_POPN(1);
    Term _f_36 = STK(0);
    Term _h_19 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_22 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_22 + 0] = _f_36;
      e.mem[_t_22 + 1] = _h_19;
      e.mem[_t_22 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_22);
    }
    r0 = _f_36;
    r1 = _h_19;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k129)
    WL_POPN(2);
    Term _f_39 = STK(0);
    Term _f_40 = STK(1);
    Term _d1_0 = r0;
    WL_OPEN
    u32 _v_3 = 0;
    Term _o_4[1];
    if (spin_21(e, _o_4, _f_39, _d1_0) == 0) {
      return 0;
    }
    _v_3 = (u32)_o_4[0];
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_24 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_24 + 0] = _f_40;
      e.mem[_t_24 + 1] = _d1_0;
      e.mem[_t_24 + 2] = _v_3;
      return term_tsk(FID_F3_exec, _t_24);
    }
    r0 = _f_40;
    r1 = _d1_0;
    r2 = _v_3;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_exec_k130)
    WL_POPN(2);
    Term _f_43 = STK(0);
    Term _f_44 = STK(1);
    Term _d1_1 = r0;
    WL_OPEN
    u32 _v_4 = 0;
    Term _o_5[1];
    if (spin_21(e, _o_5, _f_43, _d1_1) == 0) {
      return 0;
    }
    _v_4 = (u32)_o_5[0];
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_26 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_26 + 0] = _f_44;
      e.mem[_t_26 + 1] = _d1_1;
      e.mem[_t_26 + 2] = _v_4;
      return term_tsk(FID_F3_exec, _t_26);
    }
    r0 = _f_44;
    r1 = _d1_1;
    r2 = _v_4;
    WL_JMP(FID_F3_exec);
  }}

  WL_CASE(FID_F3_plan)
    Term _c_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_F3_plan_k141;
      WL_PUSHN(1);
    } else {
      u64 _t_0 = task_node(e, FID_F3_plan_k141, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_F3_plan_k141, _t_0);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_weigh)) {
      u64 _t_1 = task_node(e, FID_F3_weigh, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _c_0;
      return term_tsk(FID_F3_weigh, _t_1);
    }
    r0 = _c_0;
    WL_JMP(FID_F3_weigh);
  }}

  WL_CASE(FID_F3_plan_k141)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_0[1];
    if (spin_30(e, _o_0, _h_0, _h_1) == 0) {
      return 0;
    }
    r0 = _o_0[0];
    WL_RETN(1);
  }}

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
        STK(0) = FID_String_length_k148;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_String_length_k148, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_String_length_k148, _t_0);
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
  WL_CASE(FID_String_length_k148)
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
  WL_CASE(FID_F3_compile)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID____Telomare_Same) {
      r0 = 0;
      r1 = term_pak(CID_F3_PEnd, 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID____Telomare_Drop) {
      r0 = 1;
      r1 = 0;
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID____Telomare_Both) {
      u64 _sp_0 = term_loc(_f_0);
      Term _f_1 = e.mem[_sp_0 + 0];
      Term _f_2 = e.mem[_sp_0 + 1];
      heap_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID_F3_compile_k155;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_F3_compile_k155, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID_F3_compile_k155, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID_F3_compile);
    } else if (term_aux(_f_0) == CID____Telomare_Left) {
      r0 = 0;
      r1 = term_ctr(CID_F3_PL, STAT_OFF + 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID____Telomare_Right) {
      r0 = 0;
      r1 = term_ctr(CID_F3_PR, STAT_OFF + 0);
      r2 = 0;
      WL_RETN(3);
    } else if (term_aux(_f_0) == CID____Telomare_Then) {
      u64 _sp_1 = term_loc(_f_0);
      Term _f_4 = e.mem[_sp_1 + 0];
      Term _f_5 = e.mem[_sp_1 + 1];
      heap_free(e, cls_fit(2), _sp_1);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID_F3_compile_k157;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID_F3_compile_k157, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID_F3_compile_k157, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID_F3_compile);
    } else if (term_aux(_f_0) == CID____Telomare_If) {
      u64 _sp_2 = term_loc(_f_0);
      Term _f_7 = e.mem[_sp_2 + 0];
      Term _f_8 = e.mem[_sp_2 + 1];
      heap_free(e, cls_fit(2), _sp_2);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_8;
        STK(1) = FID_F3_compile_k161;
        WL_PUSHN(2);
      } else {
        u64 _t_10 = task_node(e, FID_F3_compile_k161, WL_CONT, WL_IDX, 1);
        e.mem[_t_10 + 0] = _f_8;
        WL_CONT = term_tsk(FID_F3_compile_k161, _t_10);
        WL_IDX = 1;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID_F3_compile);
    } else if (term_aux(_f_0) == CID____Telomare_Br) {
      u64 _sp_3 = term_loc(_f_0);
      Term _f_10 = e.mem[_sp_3 + 0];
      Term _f_11 = e.mem[_sp_3 + 1];
      heap_free(e, cls_fit(2), _sp_3);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_11;
        STK(1) = FID_F3_compile_k163;
        WL_PUSHN(2);
      } else {
        u64 _t_16 = task_node(e, FID_F3_compile_k163, WL_CONT, WL_IDX, 1);
        e.mem[_t_16 + 0] = _f_11;
        WL_CONT = term_tsk(FID_F3_compile_k163, _t_16);
        WL_IDX = 1;
      }
      r0 = _f_10;
      _f_0 = r0;
      WL_AGAIN(FID_F3_compile);
    } else {
      u64 _sp_4 = term_loc(_f_0);
      Term _f_13 = e.mem[_sp_4 + 0];
      heap_free(e, cls_fit(1), _sp_4);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID_F3_compile_k165;
        WL_PUSHN(1);
      } else {
        u64 _t_19 = task_node(e, FID_F3_compile_k165, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_F3_compile_k165, _t_19);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID_F3_compile);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k155)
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
      STK(3) = FID_F3_compile_k156;
      WL_PUSHN(4);
    } else {
      u64 _t_1 = task_node(e, FID_F3_compile_k156, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      e.mem[_t_1 + 1] = _h_1;
      e.mem[_t_1 + 2] = _h_2;
      WL_CONT = term_tsk(FID_F3_compile_k156, _t_1);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_compile)) {
      u64 _t_2 = task_node(e, FID_F3_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID_F3_compile, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID_F3_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k156)
    WL_POPN(3);
    u32 _h_6 = STK(0);
    Term _h_7 = STK(1);
    Term _h_8 = STK(2);
    u32 _h_3 = r0;
    Term _h_4 = r1;
    Term _h_5 = r2;
    WL_OPEN
    Term _o_3[3];
    if (spin_37(e, _o_3, _h_6, _h_7, _h_8, _h_3, _h_4, _h_5) == 0) {
      return 0;
    }
    r0 = (u32)_o_3[0];
    r1 = _o_3[1];
    r2 = _o_3[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k157)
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
      STK(3) = FID_F3_compile_k158;
      WL_PUSHN(4);
    } else {
      u64 _t_4 = task_node(e, FID_F3_compile_k158, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_9;
      e.mem[_t_4 + 1] = _h_10;
      e.mem[_t_4 + 2] = _h_11;
      WL_CONT = term_tsk(FID_F3_compile_k158, _t_4);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_compile)) {
      u64 _t_5 = task_node(e, FID_F3_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID_F3_compile, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID_F3_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k158)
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
          WL_ROOM(2);
          STK(0) = _h_16;
          STK(1) = FID_F3_compile_k159;
          WL_PUSHN(2);
        } else {
          u64 _t_6 = task_node(e, FID_F3_compile_k159, WL_CONT, WL_IDX, 1);
          e.mem[_t_6 + 0] = _h_16;
          WL_CONT = term_tsk(FID_F3_compile_k159, _t_6);
          WL_IDX = 1;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_cat)) {
          u64 _t_7 = task_node(e, FID_F3_cat, WL_CONT, WL_IDX, 0);
          e.mem[_t_7 + 0] = _h_16;
          e.mem[_t_7 + 1] = _h_13;
          return term_tsk(FID_F3_cat, _t_7);
        }
        r0 = _h_16;
        r1 = _h_13;
        WL_JMP(FID_F3_cat);
      } else if (_h_12 == 1) {
        term_sink(e, _h_16);
        r0 = 1;
        r1 = 0;
        r2 = 0;
        WL_RETN(3);
      } else if (_h_12 == 2) {
        if (seq) {
          WL_ROOM(3);
          STK(0) = _h_16;
          STK(1) = _h_14;
          STK(2) = FID_F3_compile_k160;
          WL_PUSHN(3);
        } else {
          u64 _t_8 = task_node(e, FID_F3_compile_k160, WL_CONT, WL_IDX, 1);
          e.mem[_t_8 + 0] = _h_16;
          e.mem[_t_8 + 1] = _h_14;
          WL_CONT = term_tsk(FID_F3_compile_k160, _t_8);
          WL_IDX = 2;
        }
        if (!DEVICE && !seq && fid_nofk(FID_F3_cat)) {
          u64 _t_9 = task_node(e, FID_F3_cat, WL_CONT, WL_IDX, 0);
          e.mem[_t_9 + 0] = _h_16;
          e.mem[_t_9 + 1] = _h_13;
          return term_tsk(FID_F3_cat, _t_9);
        }
        r0 = _h_16;
        r1 = _h_13;
        WL_JMP(FID_F3_cat);
      } else if (_h_12 == 3) {
        u64 _nd_0 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_0 + 0] = _h_13;
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_F3_Opt, _nd_0);
        WL_RETN(3);
      } else if (_h_12 == 4) {
        u64 _nd_1 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_1 + 0] = _h_13;
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_F3_Opn, _nd_1);
        WL_RETN(3);
      } else if (_h_12 == 5) {
        u64 _nd_2 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_2 + 0] = _h_14;
        u64 _nd_3 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_3 + 0] = _h_13;
        e.mem[_nd_3 + 1] = term_ctr(CID_F3_Opt, _nd_2);
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_F3_Sel, _nd_3);
        WL_RETN(3);
      } else if (_h_12 == 6) {
        u64 _nd_4 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_4 + 0] = _h_14;
        u64 _nd_5 = heap_alloc(e, cls_fit(2));
        e.mem[_nd_5 + 0] = _h_13;
        e.mem[_nd_5 + 1] = term_ctr(CID_F3_Opn, _nd_4);
        r0 = 2;
        r1 = _h_16;
        r2 = term_ctr(CID_F3_Sel, _nd_5);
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
      if (spin_25(e, _o_4, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_4 = _o_4[0];
      u64 _nd_6 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_6 + 0] = term_pak(CID_F3_Zap, 0);
      e.mem[_nd_6 + 1] = _v_4;
      r0 = 7;
      r1 = term_ctr(CID_F3_Seq, _nd_6);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 2) {
      Term _v_5 = 0;
      Term _o_5[1];
      if (spin_25(e, _o_5, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_5 = _o_5[0];
      u64 _nd_7 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_7 + 0] = _h_17;
      e.mem[_nd_7 + 1] = _v_5;
      r0 = 2;
      r1 = _h_16;
      r2 = term_ctr(CID_F3_Seq, _nd_7);
      WL_RETN(3);
    } else if (_h_15 == 3) {
      u64 _nd_8 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_8 + 0] = _h_16;
      Term _v_6 = 0;
      Term _o_6[1];
      if (spin_25(e, _o_6, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_6 = _o_6[0];
      u64 _nd_9 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_9 + 0] = term_ctr(CID_F3_Opt, _nd_8);
      e.mem[_nd_9 + 1] = _v_6;
      r0 = 7;
      r1 = term_ctr(CID_F3_Seq, _nd_9);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 4) {
      u64 _nd_10 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_10 + 0] = _h_16;
      Term _v_7 = 0;
      Term _o_7[1];
      if (spin_25(e, _o_7, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_7 = _o_7[0];
      u64 _nd_11 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_11 + 0] = term_ctr(CID_F3_Opn, _nd_10);
      e.mem[_nd_11 + 1] = _v_7;
      r0 = 7;
      r1 = term_ctr(CID_F3_Seq, _nd_11);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 5) {
      u64 _nd_12 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_12 + 0] = _h_17;
      u64 _nd_13 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_13 + 0] = _h_16;
      e.mem[_nd_13 + 1] = term_ctr(CID_F3_Opt, _nd_12);
      Term _v_8 = 0;
      Term _o_8[1];
      if (spin_25(e, _o_8, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_8 = _o_8[0];
      u64 _nd_14 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_14 + 0] = term_ctr(CID_F3_Sel, _nd_13);
      e.mem[_nd_14 + 1] = _v_8;
      r0 = 7;
      r1 = term_ctr(CID_F3_Seq, _nd_14);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_15 == 6) {
      u64 _nd_15 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_15 + 0] = _h_17;
      u64 _nd_16 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_16 + 0] = _h_16;
      e.mem[_nd_16 + 1] = term_ctr(CID_F3_Opn, _nd_15);
      Term _v_9 = 0;
      Term _o_9[1];
      if (spin_25(e, _o_9, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_9 = _o_9[0];
      u64 _nd_17 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_17 + 0] = term_ctr(CID_F3_Sel, _nd_16);
      e.mem[_nd_17 + 1] = _v_9;
      r0 = 7;
      r1 = term_ctr(CID_F3_Seq, _nd_17);
      r2 = 0;
      WL_RETN(3);
    } else {
      Term _v_10 = 0;
      Term _o_10[1];
      if (spin_25(e, _o_10, _h_12, _h_13, _h_14) == 0) {
        return 0;
      }
      _v_10 = _o_10[0];
      u64 _nd_18 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_18 + 0] = _h_16;
      e.mem[_nd_18 + 1] = _v_10;
      r0 = 7;
      r1 = term_ctr(CID_F3_Seq, _nd_18);
      r2 = 0;
      WL_RETN(3);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k159)
    WL_POPN(1);
    Term _h_19 = STK(0);
    Term _h_18 = r0;
    WL_OPEN
    term_sink(e, _h_19);
    r0 = 0;
    r1 = _h_18;
    r2 = 0;
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k160)
    WL_POPN(2);
    Term _h_21 = STK(0);
    Term _h_22 = STK(1);
    Term _h_20 = r0;
    WL_OPEN
    term_sink(e, _h_21);
    r0 = 2;
    r1 = _h_20;
    r2 = _h_22;
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k161)
    WL_POPN(1);
    Term _f_9 = STK(0);
    u32 _h_23 = r0;
    Term _h_24 = r1;
    Term _h_25 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _h_23;
      STK(1) = _h_24;
      STK(2) = _h_25;
      STK(3) = FID_F3_compile_k162;
      WL_PUSHN(4);
    } else {
      u64 _t_11 = task_node(e, FID_F3_compile_k162, WL_CONT, WL_IDX, 1);
      e.mem[_t_11 + 0] = _h_23;
      e.mem[_t_11 + 1] = _h_24;
      e.mem[_t_11 + 2] = _h_25;
      WL_CONT = term_tsk(FID_F3_compile_k162, _t_11);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_compile)) {
      u64 _t_12 = task_node(e, FID_F3_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _f_9;
      return term_tsk(FID_F3_compile, _t_12);
    }
    r0 = _f_9;
    WL_JMP(FID_F3_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k162)
    WL_POPN(3);
    u32 _h_29 = STK(0);
    Term _h_30 = STK(1);
    Term _h_31 = STK(2);
    u32 _h_26 = r0;
    Term _h_27 = r1;
    Term _h_28 = r2;
    WL_OPEN
    Term _o_19[3];
    if (spin_38(e, _o_19, _h_29, _h_30, _h_31, _h_26, _h_27, _h_28) == 0) {
      return 0;
    }
    r0 = (u32)_o_19[0];
    r1 = _o_19[1];
    r2 = _o_19[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k163)
    WL_POPN(1);
    Term _f_12 = STK(0);
    u32 _h_32 = r0;
    Term _h_33 = r1;
    Term _h_34 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _h_32;
      STK(1) = _h_33;
      STK(2) = _h_34;
      STK(3) = FID_F3_compile_k164;
      WL_PUSHN(4);
    } else {
      u64 _t_17 = task_node(e, FID_F3_compile_k164, WL_CONT, WL_IDX, 1);
      e.mem[_t_17 + 0] = _h_32;
      e.mem[_t_17 + 1] = _h_33;
      e.mem[_t_17 + 2] = _h_34;
      WL_CONT = term_tsk(FID_F3_compile_k164, _t_17);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_compile)) {
      u64 _t_18 = task_node(e, FID_F3_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_18 + 0] = _f_12;
      return term_tsk(FID_F3_compile, _t_18);
    }
    r0 = _f_12;
    WL_JMP(FID_F3_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k164)
    WL_POPN(3);
    u32 _h_38 = STK(0);
    Term _h_39 = STK(1);
    Term _h_40 = STK(2);
    u32 _h_35 = r0;
    Term _h_36 = r1;
    Term _h_37 = r2;
    WL_OPEN
    Term _o_25[3];
    if (spin_39(e, _o_25, _h_38, _h_39, _h_40, _h_35, _h_36, _h_37) == 0) {
      return 0;
    }
    r0 = (u32)_o_25[0];
    r1 = _o_25[1];
    r2 = _o_25[2];
    WL_RETN(3);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k165)
    u32 _h_41 = r0;
    Term _h_42 = r1;
    Term _h_43 = r2;
    WL_OPEN
    if (_h_41 == 0) {
      _h_42 = term_keep(e, _h_42, 1);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _h_42;
        STK(1) = FID_F3_compile_k166;
        WL_PUSHN(2);
      } else {
        u64 _t_20 = task_node(e, FID_F3_compile_k166, WL_CONT, WL_IDX, 1);
        e.mem[_t_20 + 0] = _h_42;
        WL_CONT = term_tsk(FID_F3_compile_k166, _t_20);
        WL_IDX = 1;
      }
      if (!DEVICE && !seq && fid_nofk(FID_F3_cat)) {
        u64 _t_21 = task_node(e, FID_F3_cat, WL_CONT, WL_IDX, 0);
        e.mem[_t_21 + 0] = _h_42;
        e.mem[_t_21 + 1] = _h_42;
        return term_tsk(FID_F3_cat, _t_21);
      }
      r0 = _h_42;
      r1 = _h_42;
      WL_JMP(FID_F3_cat);
    } else if (_h_41 == 1) {
      r0 = 1;
      r1 = 0;
      r2 = 0;
      WL_RETN(3);
    } else if (_h_41 == 2) {
      u64 _nd_33 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_33 + 0] = _h_42;
      e.mem[_nd_33 + 1] = _h_43;
      u64 _nd_34 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_34 + 0] = term_ctr(CID_F3_On, _nd_33);
      r0 = 7;
      r1 = term_ctr(CID_F3_Rep, _nd_34);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_41 == 3) {
      u64 _nd_35 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_35 + 0] = _h_42;
      u64 _nd_36 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_36 + 0] = term_ctr(CID_F3_Opt, _nd_35);
      r0 = 7;
      r1 = term_ctr(CID_F3_Rep, _nd_36);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_41 == 4) {
      u64 _nd_37 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_37 + 0] = _h_42;
      u64 _nd_38 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_38 + 0] = term_ctr(CID_F3_Opn, _nd_37);
      r0 = 7;
      r1 = term_ctr(CID_F3_Rep, _nd_38);
      r2 = 0;
      WL_RETN(3);
    } else if (_h_41 == 5) {
      _h_42 = term_keep(e, _h_42, 1);
      u64 _nd_39 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_39 + 0] = _h_43;
      u64 _nd_40 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_40 + 0] = _h_42;
      e.mem[_nd_40 + 1] = term_ctr(CID_F3_Opt, _nd_39);
      r0 = 5;
      r1 = _h_42;
      r2 = term_ctr(CID_F3_TwW, _nd_40);
      WL_RETN(3);
    } else if (_h_41 == 6) {
      _h_42 = term_keep(e, _h_42, 1);
      u64 _nd_41 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_41 + 0] = _h_43;
      u64 _nd_42 = heap_alloc(e, cls_fit(2));
      e.mem[_nd_42 + 0] = _h_42;
      e.mem[_nd_42 + 1] = term_ctr(CID_F3_Opn, _nd_41);
      r0 = 6;
      r1 = _h_42;
      r2 = term_ctr(CID_F3_TwU, _nd_42);
      WL_RETN(3);
    } else {
      u64 _nd_43 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_43 + 0] = _h_42;
      r0 = 7;
      r1 = term_ctr(CID_F3_Rep, _nd_43);
      r2 = 0;
      WL_RETN(3);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_compile_k166)
    WL_POPN(1);
    Term _h_45 = STK(0);
    Term _h_44 = r0;
    WL_OPEN
    term_sink(e, _h_45);
    r0 = 0;
    r1 = _h_44;
    r2 = 0;
    WL_RETN(3);
  }}
#endif

  WL_CASE(FID_F3_pgo)
    Term _c_0 = r0;
    Term _d_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _c_0;
      STK(1) = _d_0;
      STK(2) = FID_F3_pgo_k169;
      WL_PUSHN(3);
    } else {
      u64 _t_0 = task_node(e, FID_F3_pgo_k169, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _c_0;
      e.mem[_t_0 + 1] = _d_0;
      WL_CONT = term_tsk(FID_F3_pgo_k169, _t_0);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_plan)) {
      u64 _t_1 = task_node(e, FID_F3_plan, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _c_0;
      return term_tsk(FID_F3_plan, _t_1);
    }
    r0 = _c_0;
    WL_JMP(FID_F3_plan);
  }}

  WL_CASE(FID_F3_pgo_k169)
    WL_POPN(2);
    Term _c_1 = STK(0);
    Term _d_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _c_1;
      STK(1) = _h_0;
      STK(2) = FID_F3_pgo_k170;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_F3_pgo_k170, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _c_1;
      e.mem[_t_2 + 1] = _h_0;
      WL_CONT = term_tsk(FID_F3_pgo_k170, _t_2);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_pexec)) {
      u64 _t_3 = task_node(e, FID_F3_pexec, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _c_1;
      e.mem[_t_3 + 1] = _h_0;
      e.mem[_t_3 + 2] = _d_1;
      e.mem[_t_3 + 3] = 0;
      return term_tsk(FID_F3_pexec, _t_3);
    }
    r0 = _c_1;
    r1 = _h_0;
    r2 = _d_1;
    r3 = 0;
    WL_JMP(FID_F3_pexec);
  }}

  WL_CASE(FID_F3_pgo_k170)
    WL_POPN(2);
    Term _c_2 = STK(0);
    Term _h_2 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_31(e, _o_0, _h_1, _c_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    Term _o_1[1];
    if (spin_32(e, _o_1, _v_0, _h_2) == 0) {
      return 0;
    }
    r0 = _o_1[0];
    WL_RETN(1);
  }}

#if !DEVICE
  WL_CASE(FID_Nat_read_fits)
    Term _s_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _s_0;
      STK(1) = FID_Nat_read_fits_k172;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_Nat_read_fits_k172, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _s_0;
      WL_CONT = term_tsk(FID_Nat_read_fits_k172, _t_0);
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
  WL_CASE(FID_Nat_read_fits_k172)
    WL_POPN(1);
    Term _s_1 = STK(0);
    Term _n_0 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    u32 _v_1 = 0;
    Term _o_1[1];
    if (spin_40(e, _o_1, _n_0, 15ull) == 0) {
      return 0;
    }
    _v_1 = (u32)_o_1[0];
    u32 _v_2 = 0;
    Term _o_4[1];
    if (spin_41(e, _o_4, _s_1, term_ctr(CID_SCon, STAT_OFF + 32)) == 0) {
      return 0;
    }
    _v_2 = (u32)_o_4[0];
    Term _o_5[1];
    if (spin_42(e, _o_5, _v_1, _v_2) == 0) {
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
        if (spin_36(e, _o_0, _a_1, _a_2) == 0) {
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
      if (term_aux(_d_0) == CID_______Spec_Atom) {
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
          STK(2) = FID_dig_k178;
          WL_PUSHN(3);
        } else {
          u64 _t_0 = task_node(e, FID_dig_k178, WL_CONT, WL_IDX, 1);
          e.mem[_t_0 + 0] = _p_0;
          e.mem[_t_0 + 1] = _f_1;
          WL_CONT = term_tsk(FID_dig_k178, _t_0);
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
  WL_CASE(FID_dig_k178)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _f_2 = STK(1);
    u32 _x_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_0;
      STK(1) = FID_dig_k179;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_dig_k179, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _x_0;
      WL_CONT = term_tsk(FID_dig_k179, _t_1);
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
  WL_CASE(FID_dig_k179)
    WL_POPN(1);
    u32 _x_1 = STK(0);
    u32 _y_0 = r0;
    WL_OPEN
    r0 = U32_BIN(U32_BIN(U32_BIN(_x_1, *, 31ull), +, U32_BIN(_y_0, *, 17ull)), +, 1ull);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_U32_show)
    u32 _a_0 = r0;
    WL_OPEN
    u32 _s_0 = U32_BIN(_a_0, ==, 0);
    if (_s_0 == 1) {
      r0 = term_ctr(CID_SCon, STAT_OFF + 2);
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
  WL_CASE(FID_F3_one)
    Term _p_0 = r0;
    Term _d_0 = r1;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _d_0;
      STK(1) = FID_F3_one_k186;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_F3_one_k186, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _d_0;
      WL_CONT = term_tsk(FID_F3_one_k186, _t_0);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_compile)) {
      u64 _t_1 = task_node(e, FID_F3_compile, WL_CONT, WL_IDX, 0);
      e.mem[_t_1 + 0] = _p_0;
      return term_tsk(FID_F3_compile, _t_1);
    }
    r0 = _p_0;
    WL_JMP(FID_F3_compile);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_one_k186)
    WL_POPN(1);
    Term _d_1 = STK(0);
    u32 _h_0 = r0;
    Term _h_1 = r1;
    Term _h_2 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_25(e, _o_0, _h_0, _h_1, _h_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (seq) {
      WL_ROOM(2);
      STK(0) = _v_0;
      STK(1) = FID_F3_one_k187;
      WL_PUSHN(2);
    } else {
      u64 _t_2 = task_node(e, FID_F3_one_k187, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _v_0;
      WL_CONT = term_tsk(FID_F3_one_k187, _t_2);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_F3_exec)) {
      u64 _t_3 = task_node(e, FID_F3_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _v_0;
      e.mem[_t_3 + 1] = _d_1;
      e.mem[_t_3 + 2] = 0;
      return term_tsk(FID_F3_exec, _t_3);
    }
    r0 = _v_0;
    r1 = _d_1;
    r2 = 0;
    WL_JMP(FID_F3_exec);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_F3_one_k187)
    WL_POPN(1);
    Term _v_1 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    Term _o_1[1];
    if (spin_31(e, _o_1, _h_3, _v_1) == 0) {
      return 0;
    }
    r0 = _o_1[0];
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
      if (spin_43(e, _o_0, term_ctr(CID_SCon, _nd_0)) == 0) {
        return 0;
      }
      _v_0 = _o_0[0];
      if (seq) {
        WL_ROOM(2);
        STK(0) = _v_0;
        STK(1) = FID_Nat_read_k191;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_Nat_read_k191, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _v_0;
        WL_CONT = term_tsk(FID_Nat_read_k191, _t_0);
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
  WL_CASE(FID_Nat_read_k191)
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
        STK(2) = FID_dupt_k194;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_dupt_k194, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _w_0;
        WL_CONT = term_tsk(FID_dupt_k194, _t_0);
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
  WL_CASE(FID_dupt_k194)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _w_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_dupt_k195;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_dupt_k195, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_dupt_k195, _t_1);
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
  WL_CASE(FID_dupt_k195)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_______Spec_Both, _nd_0);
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
        STK(2) = FID_full_k198;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_full_k198, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _leaf_0;
        WL_CONT = term_tsk(FID_full_k198, _t_0);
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
  WL_CASE(FID_full_k198)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _leaf_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_full_k199;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_full_k199, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_full_k199, _t_1);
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
  WL_CASE(FID_full_k199)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_2);
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_1);
    r0 = term_ctr(CID_______Spec_Pair, _nd_0);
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
        STK(2) = FID_mapt_k202;
        WL_PUSHN(3);
      } else {
        u64 _t_0 = task_node(e, FID_mapt_k202, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _p_0;
        e.mem[_t_0 + 1] = _w_0;
        WL_CONT = term_tsk(FID_mapt_k202, _t_0);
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
  WL_CASE(FID_mapt_k202)
    WL_POPN(2);
    Term _p_1 = STK(0);
    Term _w_1 = STK(1);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID_mapt_k203;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID_mapt_k203, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID_mapt_k203, _t_1);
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
  WL_CASE(FID_mapt_k203)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = rfc_seal(e, term_pak(CID_______Spec_Left, 0));
    e.mem[_nd_0 + 1] = rfc_seal(e, _h_2);
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, term_pak(CID_______Spec_Right, 0));
    e.mem[_nd_1 + 1] = rfc_seal(e, _h_1);
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, term_ctr(CID_______Spec_Then, _nd_0));
    e.mem[_nd_2 + 1] = rfc_seal(e, term_ctr(CID_______Spec_Then, _nd_1));
    r0 = term_ctr(CID_______Spec_Both, _nd_2);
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
        STK(0) = FID_tw_k206;
        WL_PUSHN(1);
      } else {
        u64 _t_0 = task_node(e, FID_tw_k206, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID_tw_k206, _t_0);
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
  WL_CASE(FID_tw_k206)
    Term _h_0 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_0 + 0] = rfc_seal(e, _h_0);
    r0 = term_ctr(CID_______Spec_Twice, _nd_0);
    WL_RETN(1);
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
    if (spin_36(e, _o_0, _a_1, _a_2) == 0) {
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
        STK(1) = FID_String_append_k209;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID_String_append_k209, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_0;
        WL_CONT = term_tsk(FID_String_append_k209, _t_0);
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
  WL_CASE(FID_String_append_k209)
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
  WL_CASE(FID_show)
    Term _r_0 = r0;
    WL_OPEN
    u32 _v_0 = 0;
    Term _o_0[1];
    if (spin_44(e, _o_0, _r_0, 0ull) == 0) {
      return 0;
    }
    _v_0 = (u32)_o_0[0];
    if (seq) {
      WL_ROOM(2);
      STK(0) = _r_0;
      STK(1) = FID_show_k211;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_show_k211, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _r_0;
      WL_CONT = term_tsk(FID_show_k211, _t_0);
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
  WL_CASE(FID_show_k211)
    WL_POPN(1);
    Term _r_1 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    u32 _v_1 = 0;
    Term _o_1[1];
    if (spin_45(e, _o_1, _r_1, 0ull) == 0) {
      return 0;
    }
    _v_1 = (u32)_o_1[0];
    if (seq) {
      WL_ROOM(3);
      STK(0) = _r_1;
      STK(1) = _h_0;
      STK(2) = FID_show_k212;
      WL_PUSHN(3);
    } else {
      u64 _t_2 = task_node(e, FID_show_k212, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _r_1;
      e.mem[_t_2 + 1] = _h_0;
      WL_CONT = term_tsk(FID_show_k212, _t_2);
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
  WL_CASE(FID_show_k212)
    WL_POPN(2);
    Term _r_2 = STK(0);
    Term _h_2 = STK(1);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_2;
      STK(1) = _h_1;
      STK(2) = FID_show_k213;
      WL_PUSHN(3);
    } else {
      u64 _t_4 = task_node(e, FID_show_k213, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_2;
      e.mem[_t_4 + 1] = _h_1;
      WL_CONT = term_tsk(FID_show_k213, _t_4);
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
  WL_CASE(FID_show_k213)
    WL_POPN(2);
    Term _h_4 = STK(0);
    Term _h_5 = STK(1);
    u32 _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_4;
      STK(1) = _h_5;
      STK(2) = FID_show_k214;
      WL_PUSHN(3);
    } else {
      u64 _t_6 = task_node(e, FID_show_k214, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_4;
      e.mem[_t_6 + 1] = _h_5;
      WL_CONT = term_tsk(FID_show_k214, _t_6);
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
  WL_CASE(FID_show_k214)
    WL_POPN(2);
    Term _h_7 = STK(0);
    Term _h_8 = STK(1);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_7;
      STK(1) = _h_8;
      STK(2) = FID_show_k215;
      WL_PUSHN(3);
    } else {
      u64 _t_8 = task_node(e, FID_show_k215, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _h_7;
      e.mem[_t_8 + 1] = _h_8;
      WL_CONT = term_tsk(FID_show_k215, _t_8);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_9 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = term_ctr(CID_SCon, STAT_OFF + 45);
      e.mem[_t_9 + 1] = _h_6;
      return term_tsk(FID_String_append, _t_9);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 45);
    r1 = _h_6;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k215)
    WL_POPN(2);
    Term _h_10 = STK(0);
    Term _h_11 = STK(1);
    Term _h_9 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_10;
      STK(1) = FID_show_k216;
      WL_PUSHN(2);
    } else {
      u64 _t_10 = task_node(e, FID_show_k216, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _h_10;
      WL_CONT = term_tsk(FID_show_k216, _t_10);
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
  WL_CASE(FID_show_k216)
    WL_POPN(1);
    Term _h_13 = STK(0);
    Term _h_12 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_13;
      STK(1) = FID_show_k217;
      WL_PUSHN(2);
    } else {
      u64 _t_12 = task_node(e, FID_show_k217, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _h_13;
      WL_CONT = term_tsk(FID_show_k217, _t_12);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_13 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = term_ctr(CID_SCon, STAT_OFF + 45);
      e.mem[_t_13 + 1] = _h_12;
      return term_tsk(FID_String_append, _t_13);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 45);
    r1 = _h_12;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_show_k217)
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
  WL_CASE(FID_exec)
    Term _chip_0 = r0;
    Term _p_0 = r1;
    Term _d_0 = r2;
    WL_OPEN
    if (term_aux(_chip_0) == CID_SCon) {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _chip_0, 2, _fb_0);
      u32 _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      if (_f_0 == 109) {
        if (term_aux(_f_1) == CID_SCon) {
          Term _fb_1[2];
          u64 _sp_1 = ctr_take(e, _f_1, 2, _fb_1);
          u32 _f_2 = _fb_1[0];
          Term _f_3 = _fb_1[1];
          if (_f_2 == 97) {
            if (term_aux(_f_3) == CID_SCon) {
              Term _fb_2[2];
              u64 _sp_2 = ctr_take(e, _f_3, 2, _fb_2);
              u32 _f_4 = _fb_2[0];
              Term _f_5 = _fb_2[1];
              if (_f_4 == 110) {
                if (term_aux(_f_5) == CID_SCon) {
                  Term _fb_3[2];
                  u64 _sp_3 = ctr_take(e, _f_5, 2, _fb_3);
                  u32 _f_6 = _fb_3[0];
                  Term _f_7 = _fb_3[1];
                  if (_f_6 == 121) {
                    if (term_aux(_f_7) == CID_SNil) {
                      spare_free(e, cls_fit(2), _sp_3);
                      spare_free(e, cls_fit(2), _sp_2);
                      spare_free(e, cls_fit(2), _sp_1);
                      spare_free(e, cls_fit(2), _sp_0);
                      if (seq) {
                        WL_ROOM(2);
                        STK(0) = _d_0;
                        STK(1) = FID_exec_k220;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_0 = task_node(e, FID_exec_k220, WL_CONT, WL_IDX, 1);
                        e.mem[_t_0 + 0] = _d_0;
                        WL_CONT = term_tsk(FID_exec_k220, _t_0);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_F3_compile)) {
                        u64 _t_1 = task_node(e, FID_F3_compile, WL_CONT, WL_IDX, 0);
                        e.mem[_t_1 + 0] = _p_0;
                        return term_tsk(FID_F3_compile, _t_1);
                      }
                      r0 = _p_0;
                      WL_JMP(FID_F3_compile);
                    } else {
                      term_sink(e, _f_7);
                      spare_free(e, cls_fit(2), _sp_3);
                      spare_free(e, cls_fit(2), _sp_2);
                      spare_free(e, cls_fit(2), _sp_1);
                      spare_free(e, cls_fit(2), _sp_0);
                      if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
                        u64 _t_3 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
                        e.mem[_t_3 + 0] = _p_0;
                        e.mem[_t_3 + 1] = _d_0;
                        return term_tsk(FID_F3_one, _t_3);
                      }
                      r0 = _p_0;
                      r1 = _d_0;
                      WL_JMP(FID_F3_one);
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
                    term_sink(e, _f_7);
                    spare_free(e, cls_fit(2), _sp_3);
                    spare_free(e, cls_fit(2), _sp_2);
                    spare_free(e, cls_fit(2), _sp_1);
                    spare_free(e, cls_fit(2), _sp_0);
                    if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
                      u64 _t_4 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
                      e.mem[_t_4 + 0] = _p_0;
                      e.mem[_t_4 + 1] = _d_0;
                      return term_tsk(FID_F3_one, _t_4);
                    }
                    r0 = _p_0;
                    r1 = _d_0;
                    WL_JMP(FID_F3_one);
                  }
                } else {
                  term_sink(e, _f_5);
                  spare_free(e, cls_fit(2), _sp_2);
                  spare_free(e, cls_fit(2), _sp_1);
                  spare_free(e, cls_fit(2), _sp_0);
                  if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
                    u64 _t_5 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
                    e.mem[_t_5 + 0] = _p_0;
                    e.mem[_t_5 + 1] = _d_0;
                    return term_tsk(FID_F3_one, _t_5);
                  }
                  r0 = _p_0;
                  r1 = _d_0;
                  WL_JMP(FID_F3_one);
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
                term_sink(e, _f_5);
                spare_free(e, cls_fit(2), _sp_2);
                spare_free(e, cls_fit(2), _sp_1);
                spare_free(e, cls_fit(2), _sp_0);
                if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
                  u64 _t_6 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
                  e.mem[_t_6 + 0] = _p_0;
                  e.mem[_t_6 + 1] = _d_0;
                  return term_tsk(FID_F3_one, _t_6);
                }
                r0 = _p_0;
                r1 = _d_0;
                WL_JMP(FID_F3_one);
              }
            } else {
              term_sink(e, _f_3);
              spare_free(e, cls_fit(2), _sp_1);
              spare_free(e, cls_fit(2), _sp_0);
              if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
                u64 _t_7 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
                e.mem[_t_7 + 0] = _p_0;
                e.mem[_t_7 + 1] = _d_0;
                return term_tsk(FID_F3_one, _t_7);
              }
              r0 = _p_0;
              r1 = _d_0;
              WL_JMP(FID_F3_one);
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
            term_sink(e, _f_3);
            spare_free(e, cls_fit(2), _sp_1);
            spare_free(e, cls_fit(2), _sp_0);
            if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
              u64 _t_8 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
              e.mem[_t_8 + 0] = _p_0;
              e.mem[_t_8 + 1] = _d_0;
              return term_tsk(FID_F3_one, _t_8);
            }
            r0 = _p_0;
            r1 = _d_0;
            WL_JMP(FID_F3_one);
          }
        } else {
          term_sink(e, _f_1);
          spare_free(e, cls_fit(2), _sp_0);
          if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
            u64 _t_9 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
            e.mem[_t_9 + 0] = _p_0;
            e.mem[_t_9 + 1] = _d_0;
            return term_tsk(FID_F3_one, _t_9);
          }
          r0 = _p_0;
          r1 = _d_0;
          WL_JMP(FID_F3_one);
        }
      } else if (_f_0 == 103) {
        if (term_aux(_f_1) == CID_SCon) {
          Term _fb_4[2];
          u64 _sp_4 = ctr_take(e, _f_1, 2, _fb_4);
          u32 _f_8 = _fb_4[0];
          Term _f_9 = _fb_4[1];
          if (_f_8 == 112) {
            if (term_aux(_f_9) == CID_SCon) {
              Term _fb_5[2];
              u64 _sp_5 = ctr_take(e, _f_9, 2, _fb_5);
              u32 _f_10 = _fb_5[0];
              Term _f_11 = _fb_5[1];
              if (_f_10 == 117) {
                if (term_aux(_f_11) == CID_SNil) {
                  spare_free(e, cls_fit(2), _sp_5);
                  spare_free(e, cls_fit(2), _sp_4);
                  spare_free(e, cls_fit(2), _sp_0);
                  if (seq) {
                    WL_ROOM(2);
                    STK(0) = _d_0;
                    STK(1) = FID_exec_k221;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_10 = task_node(e, FID_exec_k221, WL_CONT, WL_IDX, 1);
                    e.mem[_t_10 + 0] = _d_0;
                    WL_CONT = term_tsk(FID_exec_k221, _t_10);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_F3_compile)) {
                    u64 _t_11 = task_node(e, FID_F3_compile, WL_CONT, WL_IDX, 0);
                    e.mem[_t_11 + 0] = _p_0;
                    return term_tsk(FID_F3_compile, _t_11);
                  }
                  r0 = _p_0;
                  WL_JMP(FID_F3_compile);
                } else {
                  term_sink(e, _f_11);
                  spare_free(e, cls_fit(2), _sp_5);
                  spare_free(e, cls_fit(2), _sp_4);
                  spare_free(e, cls_fit(2), _sp_0);
                  if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
                    u64 _t_13 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
                    e.mem[_t_13 + 0] = _p_0;
                    e.mem[_t_13 + 1] = _d_0;
                    return term_tsk(FID_F3_one, _t_13);
                  }
                  r0 = _p_0;
                  r1 = _d_0;
                  WL_JMP(FID_F3_one);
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
                term_sink(e, _f_11);
                spare_free(e, cls_fit(2), _sp_5);
                spare_free(e, cls_fit(2), _sp_4);
                spare_free(e, cls_fit(2), _sp_0);
                if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
                  u64 _t_14 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
                  e.mem[_t_14 + 0] = _p_0;
                  e.mem[_t_14 + 1] = _d_0;
                  return term_tsk(FID_F3_one, _t_14);
                }
                r0 = _p_0;
                r1 = _d_0;
                WL_JMP(FID_F3_one);
              }
            } else {
              term_sink(e, _f_9);
              spare_free(e, cls_fit(2), _sp_4);
              spare_free(e, cls_fit(2), _sp_0);
              if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
                u64 _t_15 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
                e.mem[_t_15 + 0] = _p_0;
                e.mem[_t_15 + 1] = _d_0;
                return term_tsk(FID_F3_one, _t_15);
              }
              r0 = _p_0;
              r1 = _d_0;
              WL_JMP(FID_F3_one);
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
            term_sink(e, _f_9);
            spare_free(e, cls_fit(2), _sp_4);
            spare_free(e, cls_fit(2), _sp_0);
            if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
              u64 _t_16 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
              e.mem[_t_16 + 0] = _p_0;
              e.mem[_t_16 + 1] = _d_0;
              return term_tsk(FID_F3_one, _t_16);
            }
            r0 = _p_0;
            r1 = _d_0;
            WL_JMP(FID_F3_one);
          }
        } else {
          term_sink(e, _f_1);
          spare_free(e, cls_fit(2), _sp_0);
          if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
            u64 _t_17 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
            e.mem[_t_17 + 0] = _p_0;
            e.mem[_t_17 + 1] = _d_0;
            return term_tsk(FID_F3_one, _t_17);
          }
          r0 = _p_0;
          r1 = _d_0;
          WL_JMP(FID_F3_one);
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
        term_sink(e, _f_1);
        spare_free(e, cls_fit(2), _sp_0);
        if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
          u64 _t_18 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
          e.mem[_t_18 + 0] = _p_0;
          e.mem[_t_18 + 1] = _d_0;
          return term_tsk(FID_F3_one, _t_18);
        }
        r0 = _p_0;
        r1 = _d_0;
        WL_JMP(FID_F3_one);
      }
    } else {
      term_sink(e, _chip_0);
      if (!DEVICE && !seq && fid_nofk(FID_F3_one)) {
        u64 _t_19 = task_node(e, FID_F3_one, WL_CONT, WL_IDX, 0);
        e.mem[_t_19 + 0] = _p_0;
        e.mem[_t_19 + 1] = _d_0;
        return term_tsk(FID_F3_one, _t_19);
      }
      r0 = _p_0;
      r1 = _d_0;
      WL_JMP(FID_F3_one);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_exec_k220)
    WL_POPN(1);
    Term _d_1 = STK(0);
    u32 _h_0 = r0;
    Term _h_1 = r1;
    Term _h_2 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_25(e, _o_0, _h_0, _h_1, _h_2) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    if (!DEVICE && !seq && fid_nofk(FID_F3_pgo)) {
      u64 _t_2 = task_node(e, FID_F3_pgo, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _v_0;
      e.mem[_t_2 + 1] = _d_1;
      return term_tsk(FID_F3_pgo, _t_2);
    }
    r0 = _v_0;
    r1 = _d_1;
    WL_JMP(FID_F3_pgo);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_exec_k221)
    WL_POPN(1);
    Term _d_2 = STK(0);
    u32 _h_3 = r0;
    Term _h_4 = r1;
    Term _h_5 = r2;
    WL_OPEN
    Term _v_1 = 0;
    Term _o_1[1];
    if (spin_25(e, _o_1, _h_3, _h_4, _h_5) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    if (!seq) {
      u64 _t_12 = task_node(e, FID_F3_pgo, WL_CONT, WL_IDX, 0);
      e.mem[_t_12 + 0] = _v_1;
      e.mem[_t_12 + 1] = _d_2;
      return term_tsk(FID_F3_pgo, _t_12);
    }
    r0 = _v_1;
    r1 = _d_2;
    WL_JMP(FID_F3_pgo);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of)
    Term _f_0 = r0;
    WL_OPEN
    WL_SPIN
    if (term_aux(_f_0) == CID_______Spec_Same) {
      r0 = term_pak(CID____Telomare_Same, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Spec_Drop) {
      r0 = term_pak(CID____Telomare_Drop, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Spec_Both) {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _f_0, 2, _fb_0);
      Term _f_1 = _fb_0[0];
      Term _f_2 = _fb_0[1];
      spare_free(e, cls_fit(2), _sp_0);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_2;
        STK(1) = FID____Telomare_of_k223;
        WL_PUSHN(2);
      } else {
        u64 _t_0 = task_node(e, FID____Telomare_of_k223, WL_CONT, WL_IDX, 1);
        e.mem[_t_0 + 0] = _f_2;
        WL_CONT = term_tsk(FID____Telomare_of_k223, _t_0);
        WL_IDX = 1;
      }
      r0 = _f_1;
      _f_0 = r0;
      WL_AGAIN(FID____Telomare_of);
    } else if (term_aux(_f_0) == CID_______Spec_Left) {
      r0 = term_pak(CID____Telomare_Left, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Spec_Right) {
      r0 = term_pak(CID____Telomare_Right, 0);
      WL_RETN(1);
    } else if (term_aux(_f_0) == CID_______Spec_Then) {
      Term _fb_1[2];
      u64 _sp_1 = ctr_take(e, _f_0, 2, _fb_1);
      Term _f_4 = _fb_1[0];
      Term _f_5 = _fb_1[1];
      spare_free(e, cls_fit(2), _sp_1);
      if (seq) {
        WL_ROOM(2);
        STK(0) = _f_5;
        STK(1) = FID____Telomare_of_k225;
        WL_PUSHN(2);
      } else {
        u64 _t_3 = task_node(e, FID____Telomare_of_k225, WL_CONT, WL_IDX, 1);
        e.mem[_t_3 + 0] = _f_5;
        WL_CONT = term_tsk(FID____Telomare_of_k225, _t_3);
        WL_IDX = 1;
      }
      r0 = _f_4;
      _f_0 = r0;
      WL_AGAIN(FID____Telomare_of);
    } else if (term_aux(_f_0) == CID_______Spec_If) {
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
        STK(2) = FID____Telomare_of_k227;
        WL_PUSHN(3);
      } else {
        u64 _t_6 = task_node(e, FID____Telomare_of_k227, WL_CONT, WL_IDX, 1);
        e.mem[_t_6 + 0] = _f_8;
        e.mem[_t_6 + 1] = _f_9;
        WL_CONT = term_tsk(FID____Telomare_of_k227, _t_6);
        WL_IDX = 2;
      }
      r0 = _f_7;
      _f_0 = r0;
      WL_AGAIN(FID____Telomare_of);
    } else {
      Term _fb_3[1];
      u64 _sp_3 = ctr_take(e, _f_0, 1, _fb_3);
      Term _f_13 = _fb_3[0];
      spare_free(e, cls_fit(1), _sp_3);
      if (seq) {
        WL_ROOM(1);
        STK(0) = FID____Telomare_of_k230;
        WL_PUSHN(1);
      } else {
        u64 _t_11 = task_node(e, FID____Telomare_of_k230, WL_CONT, WL_IDX, 1);
        WL_CONT = term_tsk(FID____Telomare_of_k230, _t_11);
        WL_IDX = 0;
      }
      r0 = _f_13;
      _f_0 = r0;
      WL_AGAIN(FID____Telomare_of);
    }
    WL_SPUN
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of_k223)
    WL_POPN(1);
    Term _f_3 = STK(0);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_0;
      STK(1) = FID____Telomare_of_k224;
      WL_PUSHN(2);
    } else {
      u64 _t_1 = task_node(e, FID____Telomare_of_k224, WL_CONT, WL_IDX, 1);
      e.mem[_t_1 + 0] = _h_0;
      WL_CONT = term_tsk(FID____Telomare_of_k224, _t_1);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID____Telomare_of)) {
      u64 _t_2 = task_node(e, FID____Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_2 + 0] = _f_3;
      return term_tsk(FID____Telomare_of, _t_2);
    }
    r0 = _f_3;
    WL_JMP(FID____Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of_k224)
    WL_POPN(1);
    Term _h_2 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_0 + 0] = _h_2;
    e.mem[_nd_0 + 1] = _h_1;
    r0 = term_ctr(CID____Telomare_Both, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of_k225)
    WL_POPN(1);
    Term _f_6 = STK(0);
    Term _h_3 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_3;
      STK(1) = FID____Telomare_of_k226;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID____Telomare_of_k226, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _h_3;
      WL_CONT = term_tsk(FID____Telomare_of_k226, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID____Telomare_of)) {
      u64 _t_5 = task_node(e, FID____Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_6;
      return term_tsk(FID____Telomare_of, _t_5);
    }
    r0 = _f_6;
    WL_JMP(FID____Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of_k226)
    WL_POPN(1);
    Term _h_5 = STK(0);
    Term _h_4 = r0;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = _h_5;
    e.mem[_nd_1 + 1] = _h_4;
    r0 = term_ctr(CID____Telomare_Then, _nd_1);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of_k227)
    WL_POPN(2);
    Term _f_10 = STK(0);
    Term _f_11 = STK(1);
    Term _h_6 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _f_11;
      STK(1) = _h_6;
      STK(2) = FID____Telomare_of_k228;
      WL_PUSHN(3);
    } else {
      u64 _t_7 = task_node(e, FID____Telomare_of_k228, WL_CONT, WL_IDX, 1);
      e.mem[_t_7 + 0] = _f_11;
      e.mem[_t_7 + 1] = _h_6;
      WL_CONT = term_tsk(FID____Telomare_of_k228, _t_7);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID____Telomare_of)) {
      u64 _t_8 = task_node(e, FID____Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_8 + 0] = _f_10;
      return term_tsk(FID____Telomare_of, _t_8);
    }
    r0 = _f_10;
    WL_JMP(FID____Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of_k228)
    WL_POPN(2);
    Term _f_12 = STK(0);
    Term _h_8 = STK(1);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _h_8;
      STK(1) = _h_7;
      STK(2) = FID____Telomare_of_k229;
      WL_PUSHN(3);
    } else {
      u64 _t_9 = task_node(e, FID____Telomare_of_k229, WL_CONT, WL_IDX, 1);
      e.mem[_t_9 + 0] = _h_8;
      e.mem[_t_9 + 1] = _h_7;
      WL_CONT = term_tsk(FID____Telomare_of_k229, _t_9);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID____Telomare_of)) {
      u64 _t_10 = task_node(e, FID____Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_10 + 0] = _f_12;
      return term_tsk(FID____Telomare_of, _t_10);
    }
    r0 = _f_12;
    WL_JMP(FID____Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of_k229)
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
    e.mem[_nd_3 + 1] = term_ctr(CID____Telomare_Br, _nd_2);
    r0 = term_ctr(CID____Telomare_If, _nd_3);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID____Telomare_of_k230)
    Term _h_12 = r0;
    WL_OPEN
    u64 _nd_4 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_4 + 0] = _h_12;
    r0 = term_ctr(CID____Telomare_Twice, _nd_4);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_nat)
    Term _s_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_nat_k232;
      WL_PUSHN(1);
    } else {
      u64 _t_0 = task_node(e, FID_nat_k232, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_nat_k232, _t_0);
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
  WL_CASE(FID_nat_k232)
    u32 _h_0 = r0;
    Term _h_1 = r1;
    WL_OPEN
    Term _o_0[1];
    if (spin_46(e, _o_0, _h_0, _h_1, 0) == 0) {
      return 0;
    }
    r0 = _o_0[0];
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job)
    Term _name_0 = r0;
    Term _k_0 = r1;
    Term _m_0 = r2;
    WL_OPEN
    if (term_aux(_name_0) == CID_SCon) {
      Term _fb_0[2];
      u64 _sp_0 = ctr_take(e, _name_0, 2, _fb_0);
      u32 _f_0 = _fb_0[0];
      Term _f_1 = _fb_0[1];
      if (_f_0 == 117) {
        if (term_aux(_f_1) == CID_SCon) {
          Term _fb_1[2];
          u64 _sp_1 = ctr_take(e, _f_1, 2, _fb_1);
          u32 _f_2 = _fb_1[0];
          Term _f_3 = _fb_1[1];
          if (_f_2 == 112) {
            if (term_aux(_f_3) == CID_SNil) {
              spare_free(e, cls_fit(2), _sp_1);
              spare_free(e, cls_fit(2), _sp_0);
              if (seq) {
                WL_ROOM(1);
                STK(0) = FID_job_k234;
                WL_PUSHN(1);
              } else {
                u64 _t_0 = task_node(e, FID_job_k234, WL_CONT, WL_IDX, 1);
                WL_CONT = term_tsk(FID_job_k234, _t_0);
                WL_IDX = 0;
              }
              if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                u64 _t_1 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                e.mem[_t_1 + 0] = _k_0;
                e.mem[_t_1 + 1] = term_ctr(CID_______Spec_Both, STAT_OFF + 43);
                return term_tsk(FID_tw, _t_1);
              }
              r0 = _k_0;
              r1 = term_ctr(CID_______Spec_Both, STAT_OFF + 43);
              WL_JMP(FID_tw);
            } else {
              term_sink(e, _f_3);
              spare_free(e, cls_fit(2), _sp_1);
              spare_free(e, cls_fit(2), _sp_0);
              r0 = term_pak(CID_______Spec_Same, 0);
              r1 = term_pak(CID_______Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _100_0 = ((_f_2 >> 0) & 1);
            u32 _101_0 = ((_f_2 >> 1) & 1);
            u32 _101_1 = ((_f_2 >> 2) & 1);
            u32 _101_2 = ((_f_2 >> 3) & 1);
            u32 _101_3 = ((_f_2 >> 4) & 1);
            u32 _101_4 = ((_f_2 >> 5) & 1);
            u32 _101_5 = ((_f_2 >> 6) & 1);
            u32 _101_6 = ((_f_2 >> 7) & 1);
            u32 _101_7 = ((_f_2 >> 8) & 1);
            u32 _101_8 = ((_f_2 >> 9) & 1);
            u32 _101_9 = ((_f_2 >> 10) & 1);
            u32 _101_10 = ((_f_2 >> 11) & 1);
            u32 _101_11 = ((_f_2 >> 12) & 1);
            u32 _101_12 = ((_f_2 >> 13) & 1);
            u32 _101_13 = ((_f_2 >> 14) & 1);
            u32 _101_14 = ((_f_2 >> 15) & 1);
            u32 _101_15 = ((_f_2 >> 16) & 1);
            u32 _101_16 = ((_f_2 >> 17) & 1);
            u32 _101_17 = ((_f_2 >> 18) & 1);
            u32 _101_18 = ((_f_2 >> 19) & 1);
            u32 _101_19 = ((_f_2 >> 20) & 1);
            u32 _101_20 = ((_f_2 >> 21) & 1);
            u32 _101_21 = ((_f_2 >> 22) & 1);
            u32 _101_22 = ((_f_2 >> 23) & 1);
            u32 _101_23 = ((_f_2 >> 24) & 1);
            u32 _101_24 = ((_f_2 >> 25) & 1);
            u32 _101_25 = ((_f_2 >> 26) & 1);
            u32 _101_26 = ((_f_2 >> 27) & 1);
            u32 _101_27 = ((_f_2 >> 28) & 1);
            u32 _101_28 = ((_f_2 >> 29) & 1);
            u32 _101_29 = ((_f_2 >> 30) & 1);
            u32 _101_30 = ((_f_2 >> 31) & 1);
            term_sink(e, _f_3);
            spare_free(e, cls_fit(2), _sp_1);
            spare_free(e, cls_fit(2), _sp_0);
            r0 = term_pak(CID_______Spec_Same, 0);
            r1 = term_pak(CID_______Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          term_sink(e, _f_1);
          spare_free(e, cls_fit(2), _sp_0);
          r0 = term_pak(CID_______Spec_Same, 0);
          r1 = term_pak(CID_______Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if (_f_0 == 109) {
        if (term_aux(_f_1) == CID_SCon) {
          Term _fb_2[2];
          u64 _sp_2 = ctr_take(e, _f_1, 2, _fb_2);
          u32 _f_4 = _fb_2[0];
          Term _f_5 = _fb_2[1];
          if (_f_4 == 97) {
            if (term_aux(_f_5) == CID_SCon) {
              Term _fb_3[2];
              u64 _sp_3 = ctr_take(e, _f_5, 2, _fb_3);
              u32 _f_6 = _fb_3[0];
              Term _f_7 = _fb_3[1];
              if (_f_6 == 112) {
                if (term_aux(_f_7) == CID_SNil) {
                  spare_free(e, cls_fit(2), _sp_3);
                  spare_free(e, cls_fit(2), _sp_2);
                  spare_free(e, cls_fit(2), _sp_0);
                  if (seq) {
                    WL_ROOM(2);
                    STK(0) = _k_0;
                    STK(1) = FID_job_k235;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_2 = task_node(e, FID_job_k235, WL_CONT, WL_IDX, 1);
                    e.mem[_t_2 + 0] = _k_0;
                    WL_CONT = term_tsk(FID_job_k235, _t_2);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_3 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_3 + 0] = _m_0;
                    e.mem[_t_3 + 1] = term_ctr(CID_______Spec_If, STAT_OFF + 40);
                    return term_tsk(FID_tw, _t_3);
                  }
                  r0 = _m_0;
                  r1 = term_ctr(CID_______Spec_If, STAT_OFF + 40);
                  WL_JMP(FID_tw);
                } else {
                  term_sink(e, _f_7);
                  spare_free(e, cls_fit(2), _sp_3);
                  spare_free(e, cls_fit(2), _sp_2);
                  spare_free(e, cls_fit(2), _sp_0);
                  r0 = term_pak(CID_______Spec_Same, 0);
                  r1 = term_pak(CID_______Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _292_0 = ((_f_6 >> 0) & 1);
                u32 _293_0 = ((_f_6 >> 1) & 1);
                u32 _293_1 = ((_f_6 >> 2) & 1);
                u32 _293_2 = ((_f_6 >> 3) & 1);
                u32 _293_3 = ((_f_6 >> 4) & 1);
                u32 _293_4 = ((_f_6 >> 5) & 1);
                u32 _293_5 = ((_f_6 >> 6) & 1);
                u32 _293_6 = ((_f_6 >> 7) & 1);
                u32 _293_7 = ((_f_6 >> 8) & 1);
                u32 _293_8 = ((_f_6 >> 9) & 1);
                u32 _293_9 = ((_f_6 >> 10) & 1);
                u32 _293_10 = ((_f_6 >> 11) & 1);
                u32 _293_11 = ((_f_6 >> 12) & 1);
                u32 _293_12 = ((_f_6 >> 13) & 1);
                u32 _293_13 = ((_f_6 >> 14) & 1);
                u32 _293_14 = ((_f_6 >> 15) & 1);
                u32 _293_15 = ((_f_6 >> 16) & 1);
                u32 _293_16 = ((_f_6 >> 17) & 1);
                u32 _293_17 = ((_f_6 >> 18) & 1);
                u32 _293_18 = ((_f_6 >> 19) & 1);
                u32 _293_19 = ((_f_6 >> 20) & 1);
                u32 _293_20 = ((_f_6 >> 21) & 1);
                u32 _293_21 = ((_f_6 >> 22) & 1);
                u32 _293_22 = ((_f_6 >> 23) & 1);
                u32 _293_23 = ((_f_6 >> 24) & 1);
                u32 _293_24 = ((_f_6 >> 25) & 1);
                u32 _293_25 = ((_f_6 >> 26) & 1);
                u32 _293_26 = ((_f_6 >> 27) & 1);
                u32 _293_27 = ((_f_6 >> 28) & 1);
                u32 _293_28 = ((_f_6 >> 29) & 1);
                u32 _293_29 = ((_f_6 >> 30) & 1);
                u32 _293_30 = ((_f_6 >> 31) & 1);
                term_sink(e, _f_7);
                spare_free(e, cls_fit(2), _sp_3);
                spare_free(e, cls_fit(2), _sp_2);
                spare_free(e, cls_fit(2), _sp_0);
                r0 = term_pak(CID_______Spec_Same, 0);
                r1 = term_pak(CID_______Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              term_sink(e, _f_5);
              spare_free(e, cls_fit(2), _sp_2);
              spare_free(e, cls_fit(2), _sp_0);
              r0 = term_pak(CID_______Spec_Same, 0);
              r1 = term_pak(CID_______Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _224_0 = ((_f_4 >> 0) & 1);
            u32 _225_0 = ((_f_4 >> 1) & 1);
            u32 _225_1 = ((_f_4 >> 2) & 1);
            u32 _225_2 = ((_f_4 >> 3) & 1);
            u32 _225_3 = ((_f_4 >> 4) & 1);
            u32 _225_4 = ((_f_4 >> 5) & 1);
            u32 _225_5 = ((_f_4 >> 6) & 1);
            u32 _225_6 = ((_f_4 >> 7) & 1);
            u32 _225_7 = ((_f_4 >> 8) & 1);
            u32 _225_8 = ((_f_4 >> 9) & 1);
            u32 _225_9 = ((_f_4 >> 10) & 1);
            u32 _225_10 = ((_f_4 >> 11) & 1);
            u32 _225_11 = ((_f_4 >> 12) & 1);
            u32 _225_12 = ((_f_4 >> 13) & 1);
            u32 _225_13 = ((_f_4 >> 14) & 1);
            u32 _225_14 = ((_f_4 >> 15) & 1);
            u32 _225_15 = ((_f_4 >> 16) & 1);
            u32 _225_16 = ((_f_4 >> 17) & 1);
            u32 _225_17 = ((_f_4 >> 18) & 1);
            u32 _225_18 = ((_f_4 >> 19) & 1);
            u32 _225_19 = ((_f_4 >> 20) & 1);
            u32 _225_20 = ((_f_4 >> 21) & 1);
            u32 _225_21 = ((_f_4 >> 22) & 1);
            u32 _225_22 = ((_f_4 >> 23) & 1);
            u32 _225_23 = ((_f_4 >> 24) & 1);
            u32 _225_24 = ((_f_4 >> 25) & 1);
            u32 _225_25 = ((_f_4 >> 26) & 1);
            u32 _225_26 = ((_f_4 >> 27) & 1);
            u32 _225_27 = ((_f_4 >> 28) & 1);
            u32 _225_28 = ((_f_4 >> 29) & 1);
            u32 _225_29 = ((_f_4 >> 30) & 1);
            u32 _225_30 = ((_f_4 >> 31) & 1);
            term_sink(e, _f_5);
            spare_free(e, cls_fit(2), _sp_2);
            spare_free(e, cls_fit(2), _sp_0);
            r0 = term_pak(CID_______Spec_Same, 0);
            r1 = term_pak(CID_______Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          term_sink(e, _f_1);
          spare_free(e, cls_fit(2), _sp_0);
          r0 = term_pak(CID_______Spec_Same, 0);
          r1 = term_pak(CID_______Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if (_f_0 == 97) {
        if (term_aux(_f_1) == CID_SCon) {
          Term _fb_4[2];
          u64 _sp_4 = ctr_take(e, _f_1, 2, _fb_4);
          u32 _f_8 = _fb_4[0];
          Term _f_9 = _fb_4[1];
          if (_f_8 == 100) {
            if (term_aux(_f_9) == CID_SCon) {
              Term _fb_5[2];
              u64 _sp_5 = ctr_take(e, _f_9, 2, _fb_5);
              u32 _f_10 = _fb_5[0];
              Term _f_11 = _fb_5[1];
              if (_f_10 == 100) {
                if (term_aux(_f_11) == CID_SNil) {
                  spare_free(e, cls_fit(2), _sp_5);
                  spare_free(e, cls_fit(2), _sp_4);
                  spare_free(e, cls_fit(2), _sp_0);
                  if (seq) {
                    WL_ROOM(2);
                    STK(0) = _m_0;
                    STK(1) = FID_job_k238;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_8 = task_node(e, FID_job_k238, WL_CONT, WL_IDX, 1);
                    e.mem[_t_8 + 0] = _m_0;
                    WL_CONT = term_tsk(FID_job_k238, _t_8);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_9 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_9 + 0] = _k_0;
                    e.mem[_t_9 + 1] = term_ctr(CID_______Spec_If, STAT_OFF + 40);
                    return term_tsk(FID_tw, _t_9);
                  }
                  r0 = _k_0;
                  r1 = term_ctr(CID_______Spec_If, STAT_OFF + 40);
                  WL_JMP(FID_tw);
                } else {
                  term_sink(e, _f_11);
                  spare_free(e, cls_fit(2), _sp_5);
                  spare_free(e, cls_fit(2), _sp_4);
                  spare_free(e, cls_fit(2), _sp_0);
                  r0 = term_pak(CID_______Spec_Same, 0);
                  r1 = term_pak(CID_______Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _486_0 = ((_f_10 >> 0) & 1);
                u32 _487_0 = ((_f_10 >> 1) & 1);
                u32 _487_1 = ((_f_10 >> 2) & 1);
                u32 _487_2 = ((_f_10 >> 3) & 1);
                u32 _487_3 = ((_f_10 >> 4) & 1);
                u32 _487_4 = ((_f_10 >> 5) & 1);
                u32 _487_5 = ((_f_10 >> 6) & 1);
                u32 _487_6 = ((_f_10 >> 7) & 1);
                u32 _487_7 = ((_f_10 >> 8) & 1);
                u32 _487_8 = ((_f_10 >> 9) & 1);
                u32 _487_9 = ((_f_10 >> 10) & 1);
                u32 _487_10 = ((_f_10 >> 11) & 1);
                u32 _487_11 = ((_f_10 >> 12) & 1);
                u32 _487_12 = ((_f_10 >> 13) & 1);
                u32 _487_13 = ((_f_10 >> 14) & 1);
                u32 _487_14 = ((_f_10 >> 15) & 1);
                u32 _487_15 = ((_f_10 >> 16) & 1);
                u32 _487_16 = ((_f_10 >> 17) & 1);
                u32 _487_17 = ((_f_10 >> 18) & 1);
                u32 _487_18 = ((_f_10 >> 19) & 1);
                u32 _487_19 = ((_f_10 >> 20) & 1);
                u32 _487_20 = ((_f_10 >> 21) & 1);
                u32 _487_21 = ((_f_10 >> 22) & 1);
                u32 _487_22 = ((_f_10 >> 23) & 1);
                u32 _487_23 = ((_f_10 >> 24) & 1);
                u32 _487_24 = ((_f_10 >> 25) & 1);
                u32 _487_25 = ((_f_10 >> 26) & 1);
                u32 _487_26 = ((_f_10 >> 27) & 1);
                u32 _487_27 = ((_f_10 >> 28) & 1);
                u32 _487_28 = ((_f_10 >> 29) & 1);
                u32 _487_29 = ((_f_10 >> 30) & 1);
                u32 _487_30 = ((_f_10 >> 31) & 1);
                term_sink(e, _f_11);
                spare_free(e, cls_fit(2), _sp_5);
                spare_free(e, cls_fit(2), _sp_4);
                spare_free(e, cls_fit(2), _sp_0);
                r0 = term_pak(CID_______Spec_Same, 0);
                r1 = term_pak(CID_______Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              term_sink(e, _f_9);
              spare_free(e, cls_fit(2), _sp_4);
              spare_free(e, cls_fit(2), _sp_0);
              r0 = term_pak(CID_______Spec_Same, 0);
              r1 = term_pak(CID_______Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _418_0 = ((_f_8 >> 0) & 1);
            u32 _419_0 = ((_f_8 >> 1) & 1);
            u32 _419_1 = ((_f_8 >> 2) & 1);
            u32 _419_2 = ((_f_8 >> 3) & 1);
            u32 _419_3 = ((_f_8 >> 4) & 1);
            u32 _419_4 = ((_f_8 >> 5) & 1);
            u32 _419_5 = ((_f_8 >> 6) & 1);
            u32 _419_6 = ((_f_8 >> 7) & 1);
            u32 _419_7 = ((_f_8 >> 8) & 1);
            u32 _419_8 = ((_f_8 >> 9) & 1);
            u32 _419_9 = ((_f_8 >> 10) & 1);
            u32 _419_10 = ((_f_8 >> 11) & 1);
            u32 _419_11 = ((_f_8 >> 12) & 1);
            u32 _419_12 = ((_f_8 >> 13) & 1);
            u32 _419_13 = ((_f_8 >> 14) & 1);
            u32 _419_14 = ((_f_8 >> 15) & 1);
            u32 _419_15 = ((_f_8 >> 16) & 1);
            u32 _419_16 = ((_f_8 >> 17) & 1);
            u32 _419_17 = ((_f_8 >> 18) & 1);
            u32 _419_18 = ((_f_8 >> 19) & 1);
            u32 _419_19 = ((_f_8 >> 20) & 1);
            u32 _419_20 = ((_f_8 >> 21) & 1);
            u32 _419_21 = ((_f_8 >> 22) & 1);
            u32 _419_22 = ((_f_8 >> 23) & 1);
            u32 _419_23 = ((_f_8 >> 24) & 1);
            u32 _419_24 = ((_f_8 >> 25) & 1);
            u32 _419_25 = ((_f_8 >> 26) & 1);
            u32 _419_26 = ((_f_8 >> 27) & 1);
            u32 _419_27 = ((_f_8 >> 28) & 1);
            u32 _419_28 = ((_f_8 >> 29) & 1);
            u32 _419_29 = ((_f_8 >> 30) & 1);
            u32 _419_30 = ((_f_8 >> 31) & 1);
            term_sink(e, _f_9);
            spare_free(e, cls_fit(2), _sp_4);
            spare_free(e, cls_fit(2), _sp_0);
            r0 = term_pak(CID_______Spec_Same, 0);
            r1 = term_pak(CID_______Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          term_sink(e, _f_1);
          spare_free(e, cls_fit(2), _sp_0);
          r0 = term_pak(CID_______Spec_Same, 0);
          r1 = term_pak(CID_______Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if ((_f_0 & 1) == 1) {
        u32 _34_0 = ((_f_0 >> 1) & 1);
        u32 _35_0 = ((_f_0 >> 2) & 1);
        u32 _35_1 = ((_f_0 >> 3) & 1);
        u32 _35_2 = ((_f_0 >> 4) & 1);
        u32 _35_3 = ((_f_0 >> 5) & 1);
        u32 _35_4 = ((_f_0 >> 6) & 1);
        u32 _35_5 = ((_f_0 >> 7) & 1);
        u32 _35_6 = ((_f_0 >> 8) & 1);
        u32 _35_7 = ((_f_0 >> 9) & 1);
        u32 _35_8 = ((_f_0 >> 10) & 1);
        u32 _35_9 = ((_f_0 >> 11) & 1);
        u32 _35_10 = ((_f_0 >> 12) & 1);
        u32 _35_11 = ((_f_0 >> 13) & 1);
        u32 _35_12 = ((_f_0 >> 14) & 1);
        u32 _35_13 = ((_f_0 >> 15) & 1);
        u32 _35_14 = ((_f_0 >> 16) & 1);
        u32 _35_15 = ((_f_0 >> 17) & 1);
        u32 _35_16 = ((_f_0 >> 18) & 1);
        u32 _35_17 = ((_f_0 >> 19) & 1);
        u32 _35_18 = ((_f_0 >> 20) & 1);
        u32 _35_19 = ((_f_0 >> 21) & 1);
        u32 _35_20 = ((_f_0 >> 22) & 1);
        u32 _35_21 = ((_f_0 >> 23) & 1);
        u32 _35_22 = ((_f_0 >> 24) & 1);
        u32 _35_23 = ((_f_0 >> 25) & 1);
        u32 _35_24 = ((_f_0 >> 26) & 1);
        u32 _35_25 = ((_f_0 >> 27) & 1);
        u32 _35_26 = ((_f_0 >> 28) & 1);
        u32 _35_27 = ((_f_0 >> 29) & 1);
        u32 _35_28 = ((_f_0 >> 30) & 1);
        u32 _35_29 = ((_f_0 >> 31) & 1);
        term_sink(e, _f_1);
        spare_free(e, cls_fit(2), _sp_0);
        r0 = term_pak(CID_______Spec_Same, 0);
        r1 = term_pak(CID_______Spec_Atom, 0);
        WL_RETN(2);
      } else if (_f_0 == 100) {
        if (term_aux(_f_1) == CID_SCon) {
          Term _fb_6[2];
          u64 _sp_6 = ctr_take(e, _f_1, 2, _fb_6);
          u32 _f_12 = _fb_6[0];
          Term _f_13 = _fb_6[1];
          if (_f_12 == 111) {
            if (term_aux(_f_13) == CID_SCon) {
              Term _fb_7[2];
              u64 _sp_7 = ctr_take(e, _f_13, 2, _fb_7);
              u32 _f_14 = _fb_7[0];
              Term _f_15 = _fb_7[1];
              if (_f_14 == 119) {
                if (term_aux(_f_15) == CID_SCon) {
                  Term _fb_8[2];
                  u64 _sp_8 = ctr_take(e, _f_15, 2, _fb_8);
                  u32 _f_16 = _fb_8[0];
                  Term _f_17 = _fb_8[1];
                  if (_f_16 == 110) {
                    if (term_aux(_f_17) == CID_SNil) {
                      spare_free(e, cls_fit(2), _sp_8);
                      spare_free(e, cls_fit(2), _sp_7);
                      spare_free(e, cls_fit(2), _sp_6);
                      spare_free(e, cls_fit(2), _sp_0);
                      if (seq) {
                        WL_ROOM(2);
                        STK(0) = _m_0;
                        STK(1) = FID_job_k239;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_10 = task_node(e, FID_job_k239, WL_CONT, WL_IDX, 1);
                        e.mem[_t_10 + 0] = _m_0;
                        WL_CONT = term_tsk(FID_job_k239, _t_10);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_11 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_11 + 0] = _k_0;
                        e.mem[_t_11 + 1] = term_ctr(CID_______Spec_If, STAT_OFF + 63);
                        return term_tsk(FID_tw, _t_11);
                      }
                      r0 = _k_0;
                      r1 = term_ctr(CID_______Spec_If, STAT_OFF + 63);
                      WL_JMP(FID_tw);
                    } else {
                      term_sink(e, _f_17);
                      spare_free(e, cls_fit(2), _sp_8);
                      spare_free(e, cls_fit(2), _sp_7);
                      spare_free(e, cls_fit(2), _sp_6);
                      spare_free(e, cls_fit(2), _sp_0);
                      r0 = term_pak(CID_______Spec_Same, 0);
                      r1 = term_pak(CID_______Spec_Atom, 0);
                      WL_RETN(2);
                    }
                  } else {
                    u32 _752_0 = ((_f_16 >> 0) & 1);
                    u32 _753_0 = ((_f_16 >> 1) & 1);
                    u32 _753_1 = ((_f_16 >> 2) & 1);
                    u32 _753_2 = ((_f_16 >> 3) & 1);
                    u32 _753_3 = ((_f_16 >> 4) & 1);
                    u32 _753_4 = ((_f_16 >> 5) & 1);
                    u32 _753_5 = ((_f_16 >> 6) & 1);
                    u32 _753_6 = ((_f_16 >> 7) & 1);
                    u32 _753_7 = ((_f_16 >> 8) & 1);
                    u32 _753_8 = ((_f_16 >> 9) & 1);
                    u32 _753_9 = ((_f_16 >> 10) & 1);
                    u32 _753_10 = ((_f_16 >> 11) & 1);
                    u32 _753_11 = ((_f_16 >> 12) & 1);
                    u32 _753_12 = ((_f_16 >> 13) & 1);
                    u32 _753_13 = ((_f_16 >> 14) & 1);
                    u32 _753_14 = ((_f_16 >> 15) & 1);
                    u32 _753_15 = ((_f_16 >> 16) & 1);
                    u32 _753_16 = ((_f_16 >> 17) & 1);
                    u32 _753_17 = ((_f_16 >> 18) & 1);
                    u32 _753_18 = ((_f_16 >> 19) & 1);
                    u32 _753_19 = ((_f_16 >> 20) & 1);
                    u32 _753_20 = ((_f_16 >> 21) & 1);
                    u32 _753_21 = ((_f_16 >> 22) & 1);
                    u32 _753_22 = ((_f_16 >> 23) & 1);
                    u32 _753_23 = ((_f_16 >> 24) & 1);
                    u32 _753_24 = ((_f_16 >> 25) & 1);
                    u32 _753_25 = ((_f_16 >> 26) & 1);
                    u32 _753_26 = ((_f_16 >> 27) & 1);
                    u32 _753_27 = ((_f_16 >> 28) & 1);
                    u32 _753_28 = ((_f_16 >> 29) & 1);
                    u32 _753_29 = ((_f_16 >> 30) & 1);
                    u32 _753_30 = ((_f_16 >> 31) & 1);
                    term_sink(e, _f_17);
                    spare_free(e, cls_fit(2), _sp_8);
                    spare_free(e, cls_fit(2), _sp_7);
                    spare_free(e, cls_fit(2), _sp_6);
                    spare_free(e, cls_fit(2), _sp_0);
                    r0 = term_pak(CID_______Spec_Same, 0);
                    r1 = term_pak(CID_______Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  term_sink(e, _f_15);
                  spare_free(e, cls_fit(2), _sp_7);
                  spare_free(e, cls_fit(2), _sp_6);
                  spare_free(e, cls_fit(2), _sp_0);
                  r0 = term_pak(CID_______Spec_Same, 0);
                  r1 = term_pak(CID_______Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _684_0 = ((_f_14 >> 0) & 1);
                u32 _685_0 = ((_f_14 >> 1) & 1);
                u32 _685_1 = ((_f_14 >> 2) & 1);
                u32 _685_2 = ((_f_14 >> 3) & 1);
                u32 _685_3 = ((_f_14 >> 4) & 1);
                u32 _685_4 = ((_f_14 >> 5) & 1);
                u32 _685_5 = ((_f_14 >> 6) & 1);
                u32 _685_6 = ((_f_14 >> 7) & 1);
                u32 _685_7 = ((_f_14 >> 8) & 1);
                u32 _685_8 = ((_f_14 >> 9) & 1);
                u32 _685_9 = ((_f_14 >> 10) & 1);
                u32 _685_10 = ((_f_14 >> 11) & 1);
                u32 _685_11 = ((_f_14 >> 12) & 1);
                u32 _685_12 = ((_f_14 >> 13) & 1);
                u32 _685_13 = ((_f_14 >> 14) & 1);
                u32 _685_14 = ((_f_14 >> 15) & 1);
                u32 _685_15 = ((_f_14 >> 16) & 1);
                u32 _685_16 = ((_f_14 >> 17) & 1);
                u32 _685_17 = ((_f_14 >> 18) & 1);
                u32 _685_18 = ((_f_14 >> 19) & 1);
                u32 _685_19 = ((_f_14 >> 20) & 1);
                u32 _685_20 = ((_f_14 >> 21) & 1);
                u32 _685_21 = ((_f_14 >> 22) & 1);
                u32 _685_22 = ((_f_14 >> 23) & 1);
                u32 _685_23 = ((_f_14 >> 24) & 1);
                u32 _685_24 = ((_f_14 >> 25) & 1);
                u32 _685_25 = ((_f_14 >> 26) & 1);
                u32 _685_26 = ((_f_14 >> 27) & 1);
                u32 _685_27 = ((_f_14 >> 28) & 1);
                u32 _685_28 = ((_f_14 >> 29) & 1);
                u32 _685_29 = ((_f_14 >> 30) & 1);
                u32 _685_30 = ((_f_14 >> 31) & 1);
                term_sink(e, _f_15);
                spare_free(e, cls_fit(2), _sp_7);
                spare_free(e, cls_fit(2), _sp_6);
                spare_free(e, cls_fit(2), _sp_0);
                r0 = term_pak(CID_______Spec_Same, 0);
                r1 = term_pak(CID_______Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              term_sink(e, _f_13);
              spare_free(e, cls_fit(2), _sp_6);
              spare_free(e, cls_fit(2), _sp_0);
              r0 = term_pak(CID_______Spec_Same, 0);
              r1 = term_pak(CID_______Spec_Atom, 0);
              WL_RETN(2);
            }
          } else if ((_f_12 & 3) == 3) {
            u32 _620_0 = ((_f_12 >> 2) & 1);
            u32 _621_0 = ((_f_12 >> 3) & 1);
            u32 _621_1 = ((_f_12 >> 4) & 1);
            u32 _621_2 = ((_f_12 >> 5) & 1);
            u32 _621_3 = ((_f_12 >> 6) & 1);
            u32 _621_4 = ((_f_12 >> 7) & 1);
            u32 _621_5 = ((_f_12 >> 8) & 1);
            u32 _621_6 = ((_f_12 >> 9) & 1);
            u32 _621_7 = ((_f_12 >> 10) & 1);
            u32 _621_8 = ((_f_12 >> 11) & 1);
            u32 _621_9 = ((_f_12 >> 12) & 1);
            u32 _621_10 = ((_f_12 >> 13) & 1);
            u32 _621_11 = ((_f_12 >> 14) & 1);
            u32 _621_12 = ((_f_12 >> 15) & 1);
            u32 _621_13 = ((_f_12 >> 16) & 1);
            u32 _621_14 = ((_f_12 >> 17) & 1);
            u32 _621_15 = ((_f_12 >> 18) & 1);
            u32 _621_16 = ((_f_12 >> 19) & 1);
            u32 _621_17 = ((_f_12 >> 20) & 1);
            u32 _621_18 = ((_f_12 >> 21) & 1);
            u32 _621_19 = ((_f_12 >> 22) & 1);
            u32 _621_20 = ((_f_12 >> 23) & 1);
            u32 _621_21 = ((_f_12 >> 24) & 1);
            u32 _621_22 = ((_f_12 >> 25) & 1);
            u32 _621_23 = ((_f_12 >> 26) & 1);
            u32 _621_24 = ((_f_12 >> 27) & 1);
            u32 _621_25 = ((_f_12 >> 28) & 1);
            u32 _621_26 = ((_f_12 >> 29) & 1);
            u32 _621_27 = ((_f_12 >> 30) & 1);
            u32 _621_28 = ((_f_12 >> 31) & 1);
            term_sink(e, _f_13);
            spare_free(e, cls_fit(2), _sp_6);
            spare_free(e, cls_fit(2), _sp_0);
            r0 = term_pak(CID_______Spec_Same, 0);
            r1 = term_pak(CID_______Spec_Atom, 0);
            WL_RETN(2);
          } else if (_f_12 == 117) {
            if (term_aux(_f_13) == CID_SCon) {
              Term _fb_9[2];
              u64 _sp_9 = ctr_take(e, _f_13, 2, _fb_9);
              u32 _f_18 = _fb_9[0];
              Term _f_19 = _fb_9[1];
              if (_f_18 == 112) {
                if (term_aux(_f_19) == CID_SNil) {
                  spare_free(e, cls_fit(2), _sp_9);
                  spare_free(e, cls_fit(2), _sp_6);
                  spare_free(e, cls_fit(2), _sp_0);
                  if (seq) {
                    WL_ROOM(2);
                    STK(0) = _k_0;
                    STK(1) = FID_job_k240;
                    WL_PUSHN(2);
                  } else {
                    u64 _t_12 = task_node(e, FID_job_k240, WL_CONT, WL_IDX, 1);
                    e.mem[_t_12 + 0] = _k_0;
                    WL_CONT = term_tsk(FID_job_k240, _t_12);
                    WL_IDX = 1;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_13 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_13 + 0] = _m_0;
                    e.mem[_t_13 + 1] = term_ctr(CID_______Spec_If, STAT_OFF + 40);
                    return term_tsk(FID_tw, _t_13);
                  }
                  r0 = _m_0;
                  r1 = term_ctr(CID_______Spec_If, STAT_OFF + 40);
                  WL_JMP(FID_tw);
                } else {
                  term_sink(e, _f_19);
                  spare_free(e, cls_fit(2), _sp_9);
                  spare_free(e, cls_fit(2), _sp_6);
                  spare_free(e, cls_fit(2), _sp_0);
                  r0 = term_pak(CID_______Spec_Same, 0);
                  r1 = term_pak(CID_______Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _880_0 = ((_f_18 >> 0) & 1);
                u32 _881_0 = ((_f_18 >> 1) & 1);
                u32 _881_1 = ((_f_18 >> 2) & 1);
                u32 _881_2 = ((_f_18 >> 3) & 1);
                u32 _881_3 = ((_f_18 >> 4) & 1);
                u32 _881_4 = ((_f_18 >> 5) & 1);
                u32 _881_5 = ((_f_18 >> 6) & 1);
                u32 _881_6 = ((_f_18 >> 7) & 1);
                u32 _881_7 = ((_f_18 >> 8) & 1);
                u32 _881_8 = ((_f_18 >> 9) & 1);
                u32 _881_9 = ((_f_18 >> 10) & 1);
                u32 _881_10 = ((_f_18 >> 11) & 1);
                u32 _881_11 = ((_f_18 >> 12) & 1);
                u32 _881_12 = ((_f_18 >> 13) & 1);
                u32 _881_13 = ((_f_18 >> 14) & 1);
                u32 _881_14 = ((_f_18 >> 15) & 1);
                u32 _881_15 = ((_f_18 >> 16) & 1);
                u32 _881_16 = ((_f_18 >> 17) & 1);
                u32 _881_17 = ((_f_18 >> 18) & 1);
                u32 _881_18 = ((_f_18 >> 19) & 1);
                u32 _881_19 = ((_f_18 >> 20) & 1);
                u32 _881_20 = ((_f_18 >> 21) & 1);
                u32 _881_21 = ((_f_18 >> 22) & 1);
                u32 _881_22 = ((_f_18 >> 23) & 1);
                u32 _881_23 = ((_f_18 >> 24) & 1);
                u32 _881_24 = ((_f_18 >> 25) & 1);
                u32 _881_25 = ((_f_18 >> 26) & 1);
                u32 _881_26 = ((_f_18 >> 27) & 1);
                u32 _881_27 = ((_f_18 >> 28) & 1);
                u32 _881_28 = ((_f_18 >> 29) & 1);
                u32 _881_29 = ((_f_18 >> 30) & 1);
                u32 _881_30 = ((_f_18 >> 31) & 1);
                term_sink(e, _f_19);
                spare_free(e, cls_fit(2), _sp_9);
                spare_free(e, cls_fit(2), _sp_6);
                spare_free(e, cls_fit(2), _sp_0);
                r0 = term_pak(CID_______Spec_Same, 0);
                r1 = term_pak(CID_______Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              term_sink(e, _f_13);
              spare_free(e, cls_fit(2), _sp_6);
              spare_free(e, cls_fit(2), _sp_0);
              r0 = term_pak(CID_______Spec_Same, 0);
              r1 = term_pak(CID_______Spec_Atom, 0);
              WL_RETN(2);
            }
          } else if ((_f_12 & 3) == 1) {
            u32 _816_0 = ((_f_12 >> 2) & 1);
            u32 _817_0 = ((_f_12 >> 3) & 1);
            u32 _817_1 = ((_f_12 >> 4) & 1);
            u32 _817_2 = ((_f_12 >> 5) & 1);
            u32 _817_3 = ((_f_12 >> 6) & 1);
            u32 _817_4 = ((_f_12 >> 7) & 1);
            u32 _817_5 = ((_f_12 >> 8) & 1);
            u32 _817_6 = ((_f_12 >> 9) & 1);
            u32 _817_7 = ((_f_12 >> 10) & 1);
            u32 _817_8 = ((_f_12 >> 11) & 1);
            u32 _817_9 = ((_f_12 >> 12) & 1);
            u32 _817_10 = ((_f_12 >> 13) & 1);
            u32 _817_11 = ((_f_12 >> 14) & 1);
            u32 _817_12 = ((_f_12 >> 15) & 1);
            u32 _817_13 = ((_f_12 >> 16) & 1);
            u32 _817_14 = ((_f_12 >> 17) & 1);
            u32 _817_15 = ((_f_12 >> 18) & 1);
            u32 _817_16 = ((_f_12 >> 19) & 1);
            u32 _817_17 = ((_f_12 >> 20) & 1);
            u32 _817_18 = ((_f_12 >> 21) & 1);
            u32 _817_19 = ((_f_12 >> 22) & 1);
            u32 _817_20 = ((_f_12 >> 23) & 1);
            u32 _817_21 = ((_f_12 >> 24) & 1);
            u32 _817_22 = ((_f_12 >> 25) & 1);
            u32 _817_23 = ((_f_12 >> 26) & 1);
            u32 _817_24 = ((_f_12 >> 27) & 1);
            u32 _817_25 = ((_f_12 >> 28) & 1);
            u32 _817_26 = ((_f_12 >> 29) & 1);
            u32 _817_27 = ((_f_12 >> 30) & 1);
            u32 _817_28 = ((_f_12 >> 31) & 1);
            term_sink(e, _f_13);
            spare_free(e, cls_fit(2), _sp_6);
            spare_free(e, cls_fit(2), _sp_0);
            r0 = term_pak(CID_______Spec_Same, 0);
            r1 = term_pak(CID_______Spec_Atom, 0);
            WL_RETN(2);
          } else if (_f_12 == 98) {
            if (term_aux(_f_13) == CID_SCon) {
              Term _fb_10[2];
              u64 _sp_10 = ctr_take(e, _f_13, 2, _fb_10);
              u32 _f_20 = _fb_10[0];
              Term _f_21 = _fb_10[1];
              if (_f_20 == 108) {
                if (term_aux(_f_21) == CID_SNil) {
                  spare_free(e, cls_fit(2), _sp_10);
                  spare_free(e, cls_fit(2), _sp_6);
                  spare_free(e, cls_fit(2), _sp_0);
                  if (seq) {
                    WL_ROOM(1);
                    STK(0) = FID_job_k242;
                    WL_PUSHN(1);
                  } else {
                    u64 _t_16 = task_node(e, FID_job_k242, WL_CONT, WL_IDX, 1);
                    WL_CONT = term_tsk(FID_job_k242, _t_16);
                    WL_IDX = 0;
                  }
                  if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                    u64 _t_17 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                    e.mem[_t_17 + 0] = _k_0;
                    e.mem[_t_17 + 1] = term_ctr(CID_______Spec_Both, STAT_OFF + 66);
                    return term_tsk(FID_tw, _t_17);
                  }
                  r0 = _k_0;
                  r1 = term_ctr(CID_______Spec_Both, STAT_OFF + 66);
                  WL_JMP(FID_tw);
                } else {
                  term_sink(e, _f_21);
                  spare_free(e, cls_fit(2), _sp_10);
                  spare_free(e, cls_fit(2), _sp_6);
                  spare_free(e, cls_fit(2), _sp_0);
                  r0 = term_pak(CID_______Spec_Same, 0);
                  r1 = term_pak(CID_______Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _1010_0 = ((_f_20 >> 0) & 1);
                u32 _1011_0 = ((_f_20 >> 1) & 1);
                u32 _1011_1 = ((_f_20 >> 2) & 1);
                u32 _1011_2 = ((_f_20 >> 3) & 1);
                u32 _1011_3 = ((_f_20 >> 4) & 1);
                u32 _1011_4 = ((_f_20 >> 5) & 1);
                u32 _1011_5 = ((_f_20 >> 6) & 1);
                u32 _1011_6 = ((_f_20 >> 7) & 1);
                u32 _1011_7 = ((_f_20 >> 8) & 1);
                u32 _1011_8 = ((_f_20 >> 9) & 1);
                u32 _1011_9 = ((_f_20 >> 10) & 1);
                u32 _1011_10 = ((_f_20 >> 11) & 1);
                u32 _1011_11 = ((_f_20 >> 12) & 1);
                u32 _1011_12 = ((_f_20 >> 13) & 1);
                u32 _1011_13 = ((_f_20 >> 14) & 1);
                u32 _1011_14 = ((_f_20 >> 15) & 1);
                u32 _1011_15 = ((_f_20 >> 16) & 1);
                u32 _1011_16 = ((_f_20 >> 17) & 1);
                u32 _1011_17 = ((_f_20 >> 18) & 1);
                u32 _1011_18 = ((_f_20 >> 19) & 1);
                u32 _1011_19 = ((_f_20 >> 20) & 1);
                u32 _1011_20 = ((_f_20 >> 21) & 1);
                u32 _1011_21 = ((_f_20 >> 22) & 1);
                u32 _1011_22 = ((_f_20 >> 23) & 1);
                u32 _1011_23 = ((_f_20 >> 24) & 1);
                u32 _1011_24 = ((_f_20 >> 25) & 1);
                u32 _1011_25 = ((_f_20 >> 26) & 1);
                u32 _1011_26 = ((_f_20 >> 27) & 1);
                u32 _1011_27 = ((_f_20 >> 28) & 1);
                u32 _1011_28 = ((_f_20 >> 29) & 1);
                u32 _1011_29 = ((_f_20 >> 30) & 1);
                u32 _1011_30 = ((_f_20 >> 31) & 1);
                term_sink(e, _f_21);
                spare_free(e, cls_fit(2), _sp_10);
                spare_free(e, cls_fit(2), _sp_6);
                spare_free(e, cls_fit(2), _sp_0);
                r0 = term_pak(CID_______Spec_Same, 0);
                r1 = term_pak(CID_______Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              term_sink(e, _f_13);
              spare_free(e, cls_fit(2), _sp_6);
              spare_free(e, cls_fit(2), _sp_0);
              r0 = term_pak(CID_______Spec_Same, 0);
              r1 = term_pak(CID_______Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _944_0 = ((_f_12 >> 1) & 1);
            u32 _945_0 = ((_f_12 >> 2) & 1);
            u32 _945_1 = ((_f_12 >> 3) & 1);
            u32 _945_2 = ((_f_12 >> 4) & 1);
            u32 _945_3 = ((_f_12 >> 5) & 1);
            u32 _945_4 = ((_f_12 >> 6) & 1);
            u32 _945_5 = ((_f_12 >> 7) & 1);
            u32 _945_6 = ((_f_12 >> 8) & 1);
            u32 _945_7 = ((_f_12 >> 9) & 1);
            u32 _945_8 = ((_f_12 >> 10) & 1);
            u32 _945_9 = ((_f_12 >> 11) & 1);
            u32 _945_10 = ((_f_12 >> 12) & 1);
            u32 _945_11 = ((_f_12 >> 13) & 1);
            u32 _945_12 = ((_f_12 >> 14) & 1);
            u32 _945_13 = ((_f_12 >> 15) & 1);
            u32 _945_14 = ((_f_12 >> 16) & 1);
            u32 _945_15 = ((_f_12 >> 17) & 1);
            u32 _945_16 = ((_f_12 >> 18) & 1);
            u32 _945_17 = ((_f_12 >> 19) & 1);
            u32 _945_18 = ((_f_12 >> 20) & 1);
            u32 _945_19 = ((_f_12 >> 21) & 1);
            u32 _945_20 = ((_f_12 >> 22) & 1);
            u32 _945_21 = ((_f_12 >> 23) & 1);
            u32 _945_22 = ((_f_12 >> 24) & 1);
            u32 _945_23 = ((_f_12 >> 25) & 1);
            u32 _945_24 = ((_f_12 >> 26) & 1);
            u32 _945_25 = ((_f_12 >> 27) & 1);
            u32 _945_26 = ((_f_12 >> 28) & 1);
            u32 _945_27 = ((_f_12 >> 29) & 1);
            u32 _945_28 = ((_f_12 >> 30) & 1);
            u32 _945_29 = ((_f_12 >> 31) & 1);
            term_sink(e, _f_13);
            spare_free(e, cls_fit(2), _sp_6);
            spare_free(e, cls_fit(2), _sp_0);
            r0 = term_pak(CID_______Spec_Same, 0);
            r1 = term_pak(CID_______Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          term_sink(e, _f_1);
          spare_free(e, cls_fit(2), _sp_0);
          r0 = term_pak(CID_______Spec_Same, 0);
          r1 = term_pak(CID_______Spec_Atom, 0);
          WL_RETN(2);
        }
      } else if (_f_0 == 112) {
        if (term_aux(_f_1) == CID_SCon) {
          Term _fb_11[2];
          u64 _sp_11 = ctr_take(e, _f_1, 2, _fb_11);
          u32 _f_22 = _fb_11[0];
          Term _f_23 = _fb_11[1];
          if (_f_22 == 111) {
            if (term_aux(_f_23) == CID_SCon) {
              Term _fb_12[2];
              u64 _sp_12 = ctr_take(e, _f_23, 2, _fb_12);
              u32 _f_24 = _fb_12[0];
              Term _f_25 = _fb_12[1];
              if (_f_24 == 110) {
                if (term_aux(_f_25) == CID_SCon) {
                  Term _fb_13[2];
                  u64 _sp_13 = ctr_take(e, _f_25, 2, _fb_13);
                  u32 _f_26 = _fb_13[0];
                  Term _f_27 = _fb_13[1];
                  if (_f_26 == 103) {
                    if (term_aux(_f_27) == CID_SNil) {
                      spare_free(e, cls_fit(2), _sp_13);
                      spare_free(e, cls_fit(2), _sp_12);
                      spare_free(e, cls_fit(2), _sp_11);
                      spare_free(e, cls_fit(2), _sp_0);
                      if (seq) {
                        WL_ROOM(2);
                        STK(0) = _m_0;
                        STK(1) = FID_job_k243;
                        WL_PUSHN(2);
                      } else {
                        u64 _t_18 = task_node(e, FID_job_k243, WL_CONT, WL_IDX, 1);
                        e.mem[_t_18 + 0] = _m_0;
                        WL_CONT = term_tsk(FID_job_k243, _t_18);
                        WL_IDX = 1;
                      }
                      if (!DEVICE && !seq && fid_nofk(FID_tw)) {
                        u64 _t_19 = task_node(e, FID_tw, WL_CONT, WL_IDX, 0);
                        e.mem[_t_19 + 0] = _k_0;
                        e.mem[_t_19 + 1] = term_ctr(CID_______Spec_If, STAT_OFF + 70);
                        return term_tsk(FID_tw, _t_19);
                      }
                      r0 = _k_0;
                      r1 = term_ctr(CID_______Spec_If, STAT_OFF + 70);
                      WL_JMP(FID_tw);
                    } else {
                      term_sink(e, _f_27);
                      spare_free(e, cls_fit(2), _sp_13);
                      spare_free(e, cls_fit(2), _sp_12);
                      spare_free(e, cls_fit(2), _sp_11);
                      spare_free(e, cls_fit(2), _sp_0);
                      r0 = term_pak(CID_______Spec_Same, 0);
                      r1 = term_pak(CID_______Spec_Atom, 0);
                      WL_RETN(2);
                    }
                  } else {
                    u32 _1272_0 = ((_f_26 >> 0) & 1);
                    u32 _1273_0 = ((_f_26 >> 1) & 1);
                    u32 _1273_1 = ((_f_26 >> 2) & 1);
                    u32 _1273_2 = ((_f_26 >> 3) & 1);
                    u32 _1273_3 = ((_f_26 >> 4) & 1);
                    u32 _1273_4 = ((_f_26 >> 5) & 1);
                    u32 _1273_5 = ((_f_26 >> 6) & 1);
                    u32 _1273_6 = ((_f_26 >> 7) & 1);
                    u32 _1273_7 = ((_f_26 >> 8) & 1);
                    u32 _1273_8 = ((_f_26 >> 9) & 1);
                    u32 _1273_9 = ((_f_26 >> 10) & 1);
                    u32 _1273_10 = ((_f_26 >> 11) & 1);
                    u32 _1273_11 = ((_f_26 >> 12) & 1);
                    u32 _1273_12 = ((_f_26 >> 13) & 1);
                    u32 _1273_13 = ((_f_26 >> 14) & 1);
                    u32 _1273_14 = ((_f_26 >> 15) & 1);
                    u32 _1273_15 = ((_f_26 >> 16) & 1);
                    u32 _1273_16 = ((_f_26 >> 17) & 1);
                    u32 _1273_17 = ((_f_26 >> 18) & 1);
                    u32 _1273_18 = ((_f_26 >> 19) & 1);
                    u32 _1273_19 = ((_f_26 >> 20) & 1);
                    u32 _1273_20 = ((_f_26 >> 21) & 1);
                    u32 _1273_21 = ((_f_26 >> 22) & 1);
                    u32 _1273_22 = ((_f_26 >> 23) & 1);
                    u32 _1273_23 = ((_f_26 >> 24) & 1);
                    u32 _1273_24 = ((_f_26 >> 25) & 1);
                    u32 _1273_25 = ((_f_26 >> 26) & 1);
                    u32 _1273_26 = ((_f_26 >> 27) & 1);
                    u32 _1273_27 = ((_f_26 >> 28) & 1);
                    u32 _1273_28 = ((_f_26 >> 29) & 1);
                    u32 _1273_29 = ((_f_26 >> 30) & 1);
                    u32 _1273_30 = ((_f_26 >> 31) & 1);
                    term_sink(e, _f_27);
                    spare_free(e, cls_fit(2), _sp_13);
                    spare_free(e, cls_fit(2), _sp_12);
                    spare_free(e, cls_fit(2), _sp_11);
                    spare_free(e, cls_fit(2), _sp_0);
                    r0 = term_pak(CID_______Spec_Same, 0);
                    r1 = term_pak(CID_______Spec_Atom, 0);
                    WL_RETN(2);
                  }
                } else {
                  term_sink(e, _f_25);
                  spare_free(e, cls_fit(2), _sp_12);
                  spare_free(e, cls_fit(2), _sp_11);
                  spare_free(e, cls_fit(2), _sp_0);
                  r0 = term_pak(CID_______Spec_Same, 0);
                  r1 = term_pak(CID_______Spec_Atom, 0);
                  WL_RETN(2);
                }
              } else {
                u32 _1204_0 = ((_f_24 >> 0) & 1);
                u32 _1205_0 = ((_f_24 >> 1) & 1);
                u32 _1205_1 = ((_f_24 >> 2) & 1);
                u32 _1205_2 = ((_f_24 >> 3) & 1);
                u32 _1205_3 = ((_f_24 >> 4) & 1);
                u32 _1205_4 = ((_f_24 >> 5) & 1);
                u32 _1205_5 = ((_f_24 >> 6) & 1);
                u32 _1205_6 = ((_f_24 >> 7) & 1);
                u32 _1205_7 = ((_f_24 >> 8) & 1);
                u32 _1205_8 = ((_f_24 >> 9) & 1);
                u32 _1205_9 = ((_f_24 >> 10) & 1);
                u32 _1205_10 = ((_f_24 >> 11) & 1);
                u32 _1205_11 = ((_f_24 >> 12) & 1);
                u32 _1205_12 = ((_f_24 >> 13) & 1);
                u32 _1205_13 = ((_f_24 >> 14) & 1);
                u32 _1205_14 = ((_f_24 >> 15) & 1);
                u32 _1205_15 = ((_f_24 >> 16) & 1);
                u32 _1205_16 = ((_f_24 >> 17) & 1);
                u32 _1205_17 = ((_f_24 >> 18) & 1);
                u32 _1205_18 = ((_f_24 >> 19) & 1);
                u32 _1205_19 = ((_f_24 >> 20) & 1);
                u32 _1205_20 = ((_f_24 >> 21) & 1);
                u32 _1205_21 = ((_f_24 >> 22) & 1);
                u32 _1205_22 = ((_f_24 >> 23) & 1);
                u32 _1205_23 = ((_f_24 >> 24) & 1);
                u32 _1205_24 = ((_f_24 >> 25) & 1);
                u32 _1205_25 = ((_f_24 >> 26) & 1);
                u32 _1205_26 = ((_f_24 >> 27) & 1);
                u32 _1205_27 = ((_f_24 >> 28) & 1);
                u32 _1205_28 = ((_f_24 >> 29) & 1);
                u32 _1205_29 = ((_f_24 >> 30) & 1);
                u32 _1205_30 = ((_f_24 >> 31) & 1);
                term_sink(e, _f_25);
                spare_free(e, cls_fit(2), _sp_12);
                spare_free(e, cls_fit(2), _sp_11);
                spare_free(e, cls_fit(2), _sp_0);
                r0 = term_pak(CID_______Spec_Same, 0);
                r1 = term_pak(CID_______Spec_Atom, 0);
                WL_RETN(2);
              }
            } else {
              term_sink(e, _f_23);
              spare_free(e, cls_fit(2), _sp_11);
              spare_free(e, cls_fit(2), _sp_0);
              r0 = term_pak(CID_______Spec_Same, 0);
              r1 = term_pak(CID_______Spec_Atom, 0);
              WL_RETN(2);
            }
          } else {
            u32 _1136_0 = ((_f_22 >> 0) & 1);
            u32 _1137_0 = ((_f_22 >> 1) & 1);
            u32 _1137_1 = ((_f_22 >> 2) & 1);
            u32 _1137_2 = ((_f_22 >> 3) & 1);
            u32 _1137_3 = ((_f_22 >> 4) & 1);
            u32 _1137_4 = ((_f_22 >> 5) & 1);
            u32 _1137_5 = ((_f_22 >> 6) & 1);
            u32 _1137_6 = ((_f_22 >> 7) & 1);
            u32 _1137_7 = ((_f_22 >> 8) & 1);
            u32 _1137_8 = ((_f_22 >> 9) & 1);
            u32 _1137_9 = ((_f_22 >> 10) & 1);
            u32 _1137_10 = ((_f_22 >> 11) & 1);
            u32 _1137_11 = ((_f_22 >> 12) & 1);
            u32 _1137_12 = ((_f_22 >> 13) & 1);
            u32 _1137_13 = ((_f_22 >> 14) & 1);
            u32 _1137_14 = ((_f_22 >> 15) & 1);
            u32 _1137_15 = ((_f_22 >> 16) & 1);
            u32 _1137_16 = ((_f_22 >> 17) & 1);
            u32 _1137_17 = ((_f_22 >> 18) & 1);
            u32 _1137_18 = ((_f_22 >> 19) & 1);
            u32 _1137_19 = ((_f_22 >> 20) & 1);
            u32 _1137_20 = ((_f_22 >> 21) & 1);
            u32 _1137_21 = ((_f_22 >> 22) & 1);
            u32 _1137_22 = ((_f_22 >> 23) & 1);
            u32 _1137_23 = ((_f_22 >> 24) & 1);
            u32 _1137_24 = ((_f_22 >> 25) & 1);
            u32 _1137_25 = ((_f_22 >> 26) & 1);
            u32 _1137_26 = ((_f_22 >> 27) & 1);
            u32 _1137_27 = ((_f_22 >> 28) & 1);
            u32 _1137_28 = ((_f_22 >> 29) & 1);
            u32 _1137_29 = ((_f_22 >> 30) & 1);
            u32 _1137_30 = ((_f_22 >> 31) & 1);
            term_sink(e, _f_23);
            spare_free(e, cls_fit(2), _sp_11);
            spare_free(e, cls_fit(2), _sp_0);
            r0 = term_pak(CID_______Spec_Same, 0);
            r1 = term_pak(CID_______Spec_Atom, 0);
            WL_RETN(2);
          }
        } else {
          term_sink(e, _f_1);
          spare_free(e, cls_fit(2), _sp_0);
          r0 = term_pak(CID_______Spec_Same, 0);
          r1 = term_pak(CID_______Spec_Atom, 0);
          WL_RETN(2);
        }
      } else {
        u32 _550_0 = ((_f_0 >> 1) & 1);
        u32 _551_0 = ((_f_0 >> 2) & 1);
        u32 _551_1 = ((_f_0 >> 3) & 1);
        u32 _551_2 = ((_f_0 >> 4) & 1);
        u32 _551_3 = ((_f_0 >> 5) & 1);
        u32 _551_4 = ((_f_0 >> 6) & 1);
        u32 _551_5 = ((_f_0 >> 7) & 1);
        u32 _551_6 = ((_f_0 >> 8) & 1);
        u32 _551_7 = ((_f_0 >> 9) & 1);
        u32 _551_8 = ((_f_0 >> 10) & 1);
        u32 _551_9 = ((_f_0 >> 11) & 1);
        u32 _551_10 = ((_f_0 >> 12) & 1);
        u32 _551_11 = ((_f_0 >> 13) & 1);
        u32 _551_12 = ((_f_0 >> 14) & 1);
        u32 _551_13 = ((_f_0 >> 15) & 1);
        u32 _551_14 = ((_f_0 >> 16) & 1);
        u32 _551_15 = ((_f_0 >> 17) & 1);
        u32 _551_16 = ((_f_0 >> 18) & 1);
        u32 _551_17 = ((_f_0 >> 19) & 1);
        u32 _551_18 = ((_f_0 >> 20) & 1);
        u32 _551_19 = ((_f_0 >> 21) & 1);
        u32 _551_20 = ((_f_0 >> 22) & 1);
        u32 _551_21 = ((_f_0 >> 23) & 1);
        u32 _551_22 = ((_f_0 >> 24) & 1);
        u32 _551_23 = ((_f_0 >> 25) & 1);
        u32 _551_24 = ((_f_0 >> 26) & 1);
        u32 _551_25 = ((_f_0 >> 27) & 1);
        u32 _551_26 = ((_f_0 >> 28) & 1);
        u32 _551_27 = ((_f_0 >> 29) & 1);
        u32 _551_28 = ((_f_0 >> 30) & 1);
        u32 _551_29 = ((_f_0 >> 31) & 1);
        term_sink(e, _f_1);
        spare_free(e, cls_fit(2), _sp_0);
        r0 = term_pak(CID_______Spec_Same, 0);
        r1 = term_pak(CID_______Spec_Atom, 0);
        WL_RETN(2);
      }
    } else {
      term_sink(e, _name_0);
      r0 = term_pak(CID_______Spec_Same, 0);
      r1 = term_pak(CID_______Spec_Atom, 0);
      WL_RETN(2);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k234)
    Term _h_0 = r0;
    WL_OPEN
    r0 = _h_0;
    r1 = term_pak(CID_______Spec_Atom, 0);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k235)
    WL_POPN(1);
    Term _k_1 = STK(0);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _k_1;
      STK(1) = FID_job_k236;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_job_k236, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _k_1;
      WL_CONT = term_tsk(FID_job_k236, _t_4);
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
  WL_CASE(FID_job_k236)
    WL_POPN(1);
    Term _k_2 = STK(0);
    Term _h_2 = r0;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_47(e, _o_0, ((u64)1000ull), term_pak(CID_______Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    u64 _nd_1 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_1 + 0] = rfc_seal(e, _v_0);
    e.mem[_nd_1 + 1] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_2;
      STK(1) = FID_job_k237;
      WL_PUSHN(2);
    } else {
      u64 _t_6 = task_node(e, FID_job_k237, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _h_2;
      WL_CONT = term_tsk(FID_job_k237, _t_6);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_full)) {
      u64 _t_7 = task_node(e, FID_full, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _k_2;
      e.mem[_t_7 + 1] = term_ctr(CID_______Spec_Pair, _nd_1);
      return term_tsk(FID_full, _t_7);
    }
    r0 = _k_2;
    r1 = term_ctr(CID_______Spec_Pair, _nd_1);
    WL_JMP(FID_full);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k237)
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
  WL_CASE(FID_job_k238)
    WL_POPN(1);
    Term _m_1 = STK(0);
    Term _h_5 = r0;
    WL_OPEN
    Term _v_1 = 0;
    Term _o_1[1];
    if (spin_47(e, _o_1, _m_1, term_pak(CID_______Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_1 = _o_1[0];
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = rfc_seal(e, _v_1);
    e.mem[_nd_2 + 1] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    r0 = _h_5;
    r1 = term_ctr(CID_______Spec_Pair, _nd_2);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k239)
    WL_POPN(1);
    Term _m_2 = STK(0);
    Term _h_6 = r0;
    WL_OPEN
    Term _v_2 = 0;
    Term _o_2[1];
    if (spin_47(e, _o_2, _m_2, term_pak(CID_______Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_2 = _o_2[0];
    r0 = _h_6;
    r1 = _v_2;
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k240)
    WL_POPN(1);
    Term _k_3 = STK(0);
    Term _h_7 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_job_k241;
      WL_PUSHN(1);
    } else {
      u64 _t_14 = task_node(e, FID_job_k241, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_job_k241, _t_14);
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
  WL_CASE(FID_job_k241)
    Term _h_8 = r0;
    WL_OPEN
    Term _v_3 = 0;
    Term _o_3[1];
    if (spin_47(e, _o_3, ((u64)1000ull), term_pak(CID_______Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_3 = _o_3[0];
    u64 _nd_3 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_3 + 0] = rfc_seal(e, _v_3);
    e.mem[_nd_3 + 1] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    r0 = _h_8;
    r1 = term_ctr(CID_______Spec_Pair, _nd_3);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k242)
    Term _h_9 = r0;
    WL_OPEN
    r0 = _h_9;
    r1 = term_pak(CID_______Spec_Atom, 0);
    WL_RETN(2);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_job_k243)
    WL_POPN(1);
    Term _m_3 = STK(0);
    Term _h_10 = r0;
    WL_OPEN
    Term _v_4 = 0;
    Term _o_4[1];
    if (spin_47(e, _o_4, _m_3, term_pak(CID_______Spec_Atom, 0)) == 0) {
      return 0;
    }
    _v_4 = _o_4[0];
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = rfc_seal(e, _v_4);
    e.mem[_nd_4 + 1] = rfc_seal(e, term_pak(CID_______Spec_Atom, 0));
    r0 = _h_10;
    r1 = term_ctr(CID_______Spec_Pair, _nd_4);
    WL_RETN(2);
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
      e.mem[_t_3 + 1] = term_clo(FID_IO_bind_c286, _nd_0);
      return term_tsk(FID_Clo_apply, _t_3);
    }
    r0 = _m_0;
    r1 = term_clo(FID_IO_bind_c286, _nd_0);
    WL_JMP(FID_Clo_apply);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_IO_bind_c286)
    Term _f_1 = r0;
    Term _k_1 = r1;
    Term _x_0 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _k_1;
      STK(1) = FID_IO_bind_k287;
      WL_PUSHN(2);
    } else {
      u64 _t_0 = task_node(e, FID_IO_bind_k287, WL_CONT, WL_IDX, 1);
      e.mem[_t_0 + 0] = _k_1;
      WL_CONT = term_tsk(FID_IO_bind_k287, _t_0);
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
  WL_CASE(FID_IO_bind_k287)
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
    r0 = term_clo(FID_main_c289, 0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c289)
    Term _x_0 = r0;
    WL_OPEN
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_27 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_27 + 0] = term_clo(FID_IO_args, 0);
      e.mem[_t_27 + 1] = term_clo(FID_main_c290, 0);
      e.mem[_t_27 + 2] = _x_0;
      return term_tsk(FID_IO_bind, _t_27);
    }
    r0 = term_clo(FID_IO_args, 0);
    r1 = term_clo(FID_main_c290, 0);
    r2 = _x_0;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c290)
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
                STK(3) = FID_main_k291;
                WL_PUSHN(4);
              } else {
                u64 _t_0 = task_node(e, FID_main_k291, WL_CONT, WL_IDX, 1);
                e.mem[_t_0 + 0] = _f_2;
                e.mem[_t_0 + 1] = _f_4;
                e.mem[_t_0 + 2] = _f_8;
                WL_CONT = term_tsk(FID_main_k291, _t_0);
                WL_IDX = 3;
              }
              if (!DEVICE && !seq && fid_nofk(FID_nat)) {
                u64 _t_1 = task_node(e, FID_nat, WL_CONT, WL_IDX, 0);
                e.mem[_t_1 + 0] = _f_6;
                return term_tsk(FID_nat, _t_1);
              }
              r0 = _f_6;
              WL_JMP(FID_nat);
            } else {
              term_sink(e, _f_2);
              term_sink(e, _f_4);
              term_sink(e, _f_6);
              term_sink(e, _f_7);
              u64 _nd_13 = heap_alloc(e, cls_fit(1));
              e.mem[_nd_13 + 0] = term_ctr(CID_SCon, STAT_OFF + 169);
              heap_free(e, cls_fit(2), _sp_3);
              heap_free(e, cls_fit(2), _sp_2);
              heap_free(e, cls_fit(2), _sp_1);
              heap_free(e, cls_fit(2), _sp_0);
              r0 = term_clo(FID_IO_print, _nd_13);
              WL_RETN(1);
            }
          } else {
            term_sink(e, _f_2);
            term_sink(e, _f_4);
            term_sink(e, _f_5);
            u64 _nd_14 = heap_alloc(e, cls_fit(1));
            e.mem[_nd_14 + 0] = term_ctr(CID_SCon, STAT_OFF + 169);
            heap_free(e, cls_fit(2), _sp_2);
            heap_free(e, cls_fit(2), _sp_1);
            heap_free(e, cls_fit(2), _sp_0);
            r0 = term_clo(FID_IO_print, _nd_14);
            WL_RETN(1);
          }
        } else {
          term_sink(e, _f_2);
          term_sink(e, _f_3);
          u64 _nd_15 = heap_alloc(e, cls_fit(1));
          e.mem[_nd_15 + 0] = term_ctr(CID_SCon, STAT_OFF + 169);
          heap_free(e, cls_fit(2), _sp_1);
          heap_free(e, cls_fit(2), _sp_0);
          r0 = term_clo(FID_IO_print, _nd_15);
          WL_RETN(1);
        }
      } else {
        term_sink(e, _f_1);
        u64 _nd_16 = heap_alloc(e, cls_fit(1));
        e.mem[_nd_16 + 0] = term_ctr(CID_SCon, STAT_OFF + 169);
        heap_free(e, cls_fit(2), _sp_0);
        r0 = term_clo(FID_IO_print, _nd_16);
        WL_RETN(1);
      }
    } else {
      term_sink(e, _x_1);
      u64 _nd_17 = heap_alloc(e, cls_fit(1));
      e.mem[_nd_17 + 0] = term_ctr(CID_SCon, STAT_OFF + 169);
      r0 = term_clo(FID_IO_print, _nd_17);
      WL_RETN(1);
    }
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k291)
    WL_POPN(3);
    Term _f_10 = STK(0);
    Term _f_11 = STK(1);
    Term _f_12 = STK(2);
    Term _h_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_10;
      STK(1) = _f_11;
      STK(2) = _h_0;
      STK(3) = FID_main_k292;
      WL_PUSHN(4);
    } else {
      u64 _t_2 = task_node(e, FID_main_k292, WL_CONT, WL_IDX, 1);
      e.mem[_t_2 + 0] = _f_10;
      e.mem[_t_2 + 1] = _f_11;
      e.mem[_t_2 + 2] = _h_0;
      WL_CONT = term_tsk(FID_main_k292, _t_2);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID_nat)) {
      u64 _t_3 = task_node(e, FID_nat, WL_CONT, WL_IDX, 0);
      e.mem[_t_3 + 0] = _f_12;
      return term_tsk(FID_nat, _t_3);
    }
    r0 = _f_12;
    WL_JMP(FID_nat);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k292)
    WL_POPN(3);
    Term _f_13 = STK(0);
    Term _f_14 = STK(1);
    Term _h_2 = STK(2);
    Term _h_1 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _f_13;
      STK(1) = FID_main_k293;
      WL_PUSHN(2);
    } else {
      u64 _t_4 = task_node(e, FID_main_k293, WL_CONT, WL_IDX, 1);
      e.mem[_t_4 + 0] = _f_13;
      WL_CONT = term_tsk(FID_main_k293, _t_4);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_job)) {
      u64 _t_5 = task_node(e, FID_job, WL_CONT, WL_IDX, 0);
      e.mem[_t_5 + 0] = _f_14;
      e.mem[_t_5 + 1] = _h_2;
      e.mem[_t_5 + 2] = _h_1;
      return term_tsk(FID_job, _t_5);
    }
    r0 = _f_14;
    r1 = _h_2;
    r2 = _h_1;
    WL_JMP(FID_job);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k293)
    WL_POPN(1);
    Term _f_15 = STK(0);
    Term _h_3 = r0;
    Term _h_4 = r1;
    WL_OPEN
    u64 _nd_0 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_0 + 0] = _f_15;
    e.mem[_nd_0 + 1] = _h_3;
    e.mem[_nd_0 + 2] = _h_4;
    r0 = term_clo(FID_main_c294, _nd_0);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c294)
    Term _f_16 = r0;
    Term _h_5 = r1;
    Term _h_6 = r2;
    Term _x_2 = r3;
    WL_OPEN
    u64 _nd_1 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_1 + 0] = _f_16;
    e.mem[_nd_1 + 1] = _h_5;
    e.mem[_nd_1 + 2] = _h_6;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_26 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_26 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_26 + 1] = term_clo(FID_main_c295, _nd_1);
      e.mem[_t_26 + 2] = _x_2;
      return term_tsk(FID_IO_bind, _t_26);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c295, _nd_1);
    r2 = _x_2;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c295)
    Term _f_17 = r0;
    Term _h_7 = r1;
    Term _h_8 = r2;
    Term _x_3 = r3;
    WL_OPEN
    if (seq) {
      WL_ROOM(4);
      STK(0) = _f_17;
      STK(1) = _h_8;
      STK(2) = _x_3;
      STK(3) = FID_main_k296;
      WL_PUSHN(4);
    } else {
      u64 _t_6 = task_node(e, FID_main_k296, WL_CONT, WL_IDX, 1);
      e.mem[_t_6 + 0] = _f_17;
      e.mem[_t_6 + 1] = _h_8;
      e.mem[_t_6 + 2] = _x_3;
      WL_CONT = term_tsk(FID_main_k296, _t_6);
      WL_IDX = 3;
    }
    if (!DEVICE && !seq && fid_nofk(FID____Telomare_of)) {
      u64 _t_7 = task_node(e, FID____Telomare_of, WL_CONT, WL_IDX, 0);
      e.mem[_t_7 + 0] = _h_7;
      return term_tsk(FID____Telomare_of, _t_7);
    }
    r0 = _h_7;
    WL_JMP(FID____Telomare_of);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k296)
    WL_POPN(3);
    Term _f_18 = STK(0);
    Term _h_9 = STK(1);
    Term _x_4 = STK(2);
    Term _p_0 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _x_4;
      STK(1) = FID_main_k297;
      WL_PUSHN(2);
    } else {
      u64 _t_8 = task_node(e, FID_main_k297, WL_CONT, WL_IDX, 1);
      e.mem[_t_8 + 0] = _x_4;
      WL_CONT = term_tsk(FID_main_k297, _t_8);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_exec)) {
      u64 _t_9 = task_node(e, FID_exec, WL_CONT, WL_IDX, 0);
      e.mem[_t_9 + 0] = _f_18;
      e.mem[_t_9 + 1] = _p_0;
      e.mem[_t_9 + 2] = _h_9;
      return term_tsk(FID_exec, _t_9);
    }
    r0 = _f_18;
    r1 = _p_0;
    r2 = _h_9;
    WL_JMP(FID_exec);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k297)
    WL_POPN(1);
    Term _x_5 = STK(0);
    Term _r_0 = r0;
    WL_OPEN
    u64 _nd_2 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_2 + 0] = _x_5;
    e.mem[_nd_2 + 1] = _r_0;
    r0 = term_clo(FID_main_c298, _nd_2);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c298)
    Term _x_7 = r0;
    Term _r_1 = r1;
    Term _x_6 = r2;
    WL_OPEN
    Term _v_0 = 0;
    Term _o_0[1];
    if (spin_48(e, _o_0, _r_1) == 0) {
      return 0;
    }
    _v_0 = _o_0[0];
    u64 _nd_3 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_3 + 0] = _v_0;
    u64 _nd_4 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_4 + 0] = _x_7;
    e.mem[_nd_4 + 1] = _r_1;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_25 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_25 + 0] = term_clo(FID_IO_print_err, _nd_3);
      e.mem[_t_25 + 1] = term_clo(FID_main_c299, _nd_4);
      e.mem[_t_25 + 2] = _x_6;
      return term_tsk(FID_IO_bind, _t_25);
    }
    r0 = term_clo(FID_IO_print_err, _nd_3);
    r1 = term_clo(FID_main_c299, _nd_4);
    r2 = _x_6;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c299)
    Term _x_9 = r0;
    Term _r_2 = r1;
    Term _x_8 = r2;
    WL_OPEN
    u64 _nd_5 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_5 + 0] = _x_9;
    e.mem[_nd_5 + 1] = _r_2;
    r0 = term_clo(FID_main_c300, _nd_5);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c300)
    Term _x_11 = r0;
    Term _r_3 = r1;
    Term _x_10 = r2;
    WL_OPEN
    u64 _nd_6 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_6 + 0] = _x_11;
    e.mem[_nd_6 + 1] = _r_3;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_24 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_24 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_24 + 1] = term_clo(FID_main_c301, _nd_6);
      e.mem[_t_24 + 2] = _x_10;
      return term_tsk(FID_IO_bind, _t_24);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c301, _nd_6);
    r2 = _x_10;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c301)
    Term _x_13 = r0;
    Term _r_4 = r1;
    Term _x_12 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _x_13;
      STK(1) = _x_12;
      STK(2) = FID_main_k302;
      WL_PUSHN(3);
    } else {
      u64 _t_10 = task_node(e, FID_main_k302, WL_CONT, WL_IDX, 1);
      e.mem[_t_10 + 0] = _x_13;
      e.mem[_t_10 + 1] = _x_12;
      WL_CONT = term_tsk(FID_main_k302, _t_10);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_show)) {
      u64 _t_11 = task_node(e, FID_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_11 + 0] = _r_4;
      return term_tsk(FID_show, _t_11);
    }
    r0 = _r_4;
    WL_JMP(FID_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k302)
    WL_POPN(2);
    Term _x_14 = STK(0);
    Term _x_15 = STK(1);
    Term _h_10 = r0;
    WL_OPEN
    u64 _nd_7 = heap_alloc(e, cls_fit(3));
    e.mem[_nd_7 + 0] = _x_14;
    e.mem[_nd_7 + 1] = _x_15;
    e.mem[_nd_7 + 2] = _h_10;
    r0 = term_clo(FID_main_c303, _nd_7);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c303)
    Term _x_17 = r0;
    Term _x_18 = r1;
    Term _h_11 = r2;
    Term _x_16 = r3;
    WL_OPEN
    u64 _nd_8 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_8 + 0] = _h_11;
    u64 _nd_9 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_9 + 0] = _x_17;
    e.mem[_nd_9 + 1] = _x_18;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_23 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_23 + 0] = term_clo(FID_IO_print, _nd_8);
      e.mem[_t_23 + 1] = term_clo(FID_main_c304, _nd_9);
      e.mem[_t_23 + 2] = _x_16;
      return term_tsk(FID_IO_bind, _t_23);
    }
    r0 = term_clo(FID_IO_print, _nd_8);
    r1 = term_clo(FID_main_c304, _nd_9);
    r2 = _x_16;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c304)
    Term _x_20 = r0;
    Term _x_21 = r1;
    Term _x_19 = r2;
    WL_OPEN
    u64 _nd_10 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_10 + 0] = _x_20;
    e.mem[_nd_10 + 1] = _x_21;
    r0 = term_clo(FID_main_c305, _nd_10);
    WL_RETN(1);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c305)
    Term _x_23 = r0;
    Term _x_24 = r1;
    Term _x_22 = r2;
    WL_OPEN
    u64 _nd_11 = heap_alloc(e, cls_fit(2));
    e.mem[_nd_11 + 0] = _x_23;
    e.mem[_nd_11 + 1] = _x_24;
    if (!DEVICE && !seq && fid_nofk(FID_IO_bind)) {
      u64 _t_22 = task_node(e, FID_IO_bind, WL_CONT, WL_IDX, 0);
      e.mem[_t_22 + 0] = term_clo(FID_IO_now, 0);
      e.mem[_t_22 + 1] = term_clo(FID_main_c306, _nd_11);
      e.mem[_t_22 + 2] = _x_22;
      return term_tsk(FID_IO_bind, _t_22);
    }
    r0 = term_clo(FID_IO_now, 0);
    r1 = term_clo(FID_main_c306, _nd_11);
    r2 = _x_22;
    WL_JMP(FID_IO_bind);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_c306)
    Term _x_26 = r0;
    Term _x_27 = r1;
    Term _x_25 = r2;
    WL_OPEN
    if (seq) {
      WL_ROOM(3);
      STK(0) = _x_27;
      STK(1) = _x_25;
      STK(2) = FID_main_k307;
      WL_PUSHN(3);
    } else {
      u64 _t_12 = task_node(e, FID_main_k307, WL_CONT, WL_IDX, 1);
      e.mem[_t_12 + 0] = _x_27;
      e.mem[_t_12 + 1] = _x_25;
      WL_CONT = term_tsk(FID_main_k307, _t_12);
      WL_IDX = 2;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_13 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_13 + 0] = (_x_27 < _x_26 ? 0 : _x_27 - _x_26);
      return term_tsk(FID_Nat_show, _t_13);
    }
    r0 = (_x_27 < _x_26 ? 0 : _x_27 - _x_26);
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k307)
    WL_POPN(2);
    Term _x_28 = STK(0);
    Term _x_29 = STK(1);
    Term _h_12 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_12;
      STK(1) = FID_main_k308;
      WL_PUSHN(2);
    } else {
      u64 _t_14 = task_node(e, FID_main_k308, WL_CONT, WL_IDX, 1);
      e.mem[_t_14 + 0] = _h_12;
      WL_CONT = term_tsk(FID_main_k308, _t_14);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_Nat_show)) {
      u64 _t_15 = task_node(e, FID_Nat_show, WL_CONT, WL_IDX, 0);
      e.mem[_t_15 + 0] = (_x_29 < _x_28 ? 0 : _x_29 - _x_28);
      return term_tsk(FID_Nat_show, _t_15);
    }
    r0 = (_x_29 < _x_28 ? 0 : _x_29 - _x_28);
    WL_JMP(FID_Nat_show);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k308)
    WL_POPN(1);
    Term _h_14 = STK(0);
    Term _h_13 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(2);
      STK(0) = _h_14;
      STK(1) = FID_main_k309;
      WL_PUSHN(2);
    } else {
      u64 _t_16 = task_node(e, FID_main_k309, WL_CONT, WL_IDX, 1);
      e.mem[_t_16 + 0] = _h_14;
      WL_CONT = term_tsk(FID_main_k309, _t_16);
      WL_IDX = 1;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_17 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_17 + 0] = term_ctr(CID_SCon, STAT_OFF + 81);
      e.mem[_t_17 + 1] = _h_13;
      return term_tsk(FID_String_append, _t_17);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 81);
    r1 = _h_13;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k309)
    WL_POPN(1);
    Term _h_16 = STK(0);
    Term _h_15 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k310;
      WL_PUSHN(1);
    } else {
      u64 _t_18 = task_node(e, FID_main_k310, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k310, _t_18);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_19 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_19 + 0] = _h_16;
      e.mem[_t_19 + 1] = _h_15;
      return term_tsk(FID_String_append, _t_19);
    }
    r0 = _h_16;
    r1 = _h_15;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k310)
    Term _h_17 = r0;
    WL_OPEN
    if (seq) {
      WL_ROOM(1);
      STK(0) = FID_main_k311;
      WL_PUSHN(1);
    } else {
      u64 _t_20 = task_node(e, FID_main_k311, WL_CONT, WL_IDX, 1);
      WL_CONT = term_tsk(FID_main_k311, _t_20);
      WL_IDX = 0;
    }
    if (!DEVICE && !seq && fid_nofk(FID_String_append)) {
      u64 _t_21 = task_node(e, FID_String_append, WL_CONT, WL_IDX, 0);
      e.mem[_t_21 + 0] = term_ctr(CID_SCon, STAT_OFF + 85);
      e.mem[_t_21 + 1] = _h_17;
      return term_tsk(FID_String_append, _t_21);
    }
    r0 = term_ctr(CID_SCon, STAT_OFF + 85);
    r1 = _h_17;
    WL_JMP(FID_String_append);
  }}
#endif

#if !DEVICE
  WL_CASE(FID_main_k311)
    Term _h_18 = r0;
    WL_OPEN
    u64 _nd_12 = heap_alloc(e, cls_fit(1));
    e.mem[_nd_12 + 0] = _h_18;
    r0 = term_clo(FID_IO_print_err, _nd_12);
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
