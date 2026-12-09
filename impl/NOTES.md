# NOTES — where things stand

Resume file. Read this first after a cut. Keep it current.

## Status (update at each milestone)

- [x] impl/Telomare.bend v0: Program, run, time, space, of; one=many=gpu=plain `sem` (slow, correct)
- [x] PROOF.bend — `bend PROOF.bend --verdict` prints ALL PROOFS CHECK (all nine laws, v0)
- [x] one core fast: compile + exec in Telomare.bend, proved in Fast.bend (verdict OK)
- [x] every core: pexec + plan in Telomare.bend, proved (Fast.bend pexec_ok, many_sem); verdict OK
- [x] GPU: T.gpu = pgo!(..), proved (gpu_sem); CUDA route documented (GPU.md), never run on a GPU
- [x] command gpu mode: OpenCL route (Gpu.bend + gpu.c), runs on the RX 580, fuzzed, measured; see "The OpenCL route"
- [x] language front end (Lang.bend), command (Main.bend), impl/build.sh -> impl/bin/telomare, impl/bin/bench
- [x] impl/GUIDE.md, impl/MEASURED.md, impl/GPU.md, impl/NEEDS.md written

Built by impl/build.sh: impl/bin/telomare, impl/bin/bench. Scratch
experiments live in impl/lab/ (never /tmp: it is lost on a cut).

## Decisions

- Reading the C that `bend x.bend -o x.c` emits for my own programs is in
  bounds (the guide itself says to verify in the emitted C). Bend's sources in
  the nix store are not read.
- `T.one`, `T.many`, `T.gpu` are pure Bend. `T.gpu` is the forking evaluator
  called with `!`. Anything foreign is only behind the command's GPU mode.
- Counted time of a run = one step per form gone through (equal to S.work on
  floor programs, plus one for the branch node). Space = cells held, counted
  as trees (so >= the answer's size).

## What Bend 2.0.39 does (learned by experiment)

Checker:
- `match` only on a parameter or pattern variable. A computed value goes
  through a helper def.
- No forward references in safe code. Base's `law f: ... ; def f.helper;
  def f(..)` pattern is REFUSED in user files ("an unfilled law is a dead
  claim: live code cannot use it"). So no mutual recursion at all.
- Lazy If inside one structurally recursive def: two ways that pass the
  termination check:
  1. mode argument: `ev(f, m: Nat, d, c)`; `case If{t,p,q} 1n+z:
     ev(If{t,p,q}, z, d, ev(t, 1n, d, Atom{}))` then `case If{t,p,q} 0n:`
     matches `c`. A rebuilt `If{t,p,q}` counts as "unchanged".
  2. a sub-node: `If{t, b}` with `b = Br{p, q}`; `ev(If{t,b}, d, c) =
     ev(b, d, ev(t, d, Atom{}))`, and `Br` matches the parameter `c`.
- Constructor literals need an annotation when bound by a let:
  `+x = {Both{Same{}, Drop{}} : P}`.
- `f!(x)` and parallel lets are accepted in pure defs.

Runtime (from the emitted C):
- A term is one u64: tag | rfc bit | 16-bit constructor id | 40-bit loc.
  0-field constructors are immediates. Nat is a native u64 (max 2^48-1, past
  it the run fail-stops with "a Nat past the largest immediate").
- A def is a segment; a non-tail call pushes a frame on a per-thread stack
  (2 GiB on the host, 2048 words per lane on a GPU) and returns through an
  indirect jump; a tail self-call is a loop.
- A type that is ever copied is "hot": every constructor of it seals its
  fields (`rfc_seal`: one extra 1-word redirect cell per boxed field), and
  every share/unshare is an atomic add/sub (~20 cycles). `S.D` is hot as soon
  as Both uses d twice.
- Ownership is inferred per parameter, whole program: a parameter is
  borrowed (`term_peek`, no counts) when its def only matches it or passes
  it to borrowers AND some call site still uses the value afterwards;
  otherwise the def owns it (`ctr_take`, frees/sinks). A def that returns
  the parameter itself owns it.
- A def with no parallel let (transitively) is `nofk`: it always runs
  sequentially with stack frames. A def with one runs in "grow" mode (every
  non-tail call is a heap task) until the frontier is wide enough, then each
  lane drains sequentially. No work stealing. So `T.one` must be a separate
  def with no parallel let.
- `!` without CUDA (this machine): same binary, runs on the CPU pool.
- Timing seen: 2^24 calls of a tiny recursive def: 0.09 s on one thread.
  Naive floor interpreter: ~40 ns per loop iteration of
  `Twice^24{Both{Same, Drop}}`.

Machine:
- OpenCL: rusticl sees the RX 580 only with `RUSTICL_ENABLE=radeonsi`
  (OpenCL 3.1, SPIR-V IL 1.0-1.6, 2 GiB max alloc). Vulkan: RADV works.
- clang 21.1.8.

## Plan

1. Program = small core (floor forms, lazy If). `run` counted; `time`,
   `space` bounds; prove the nine laws with a simple evaluator first.
2. Fast evaluator: compile Program to an internal code, prove
   `exec(compile(p), d) == sem(p, d)`. Ideas, by expected gain:
   early exit of `Twice^n{If{t, step, Same}}` loops; borrowed tests and
   fused paths (fewer atomics); `Both{p, p}` evaluated once; counters for
   Twice nests.
3. `T.many`: fork only at Both nodes whose static cost is large.
4. GPU: try Bend's device dialect over OpenCL on the RX 580 (thin shim:
   host glue + dialect header, logic stays in Bend); else document and ship
   the CUDA route (impl/GPU.md).
5. Front end (parser, session command) in Bend; build.sh; GUIDE; MEASURED.

## Log

- (start) read README/Spec/LAWS, guide, base; probed runtime and GPU APIs.
- (cut 1, 13 min in) /tmp lost; restarted with scratch in impl/lab/.
- (milestone 1) v0 proved: `bend PROOF.bend --verdict` = ALL PROOFS CHECK.
  Files: impl/Telomare.bend, impl/Order.bend (Nat order lemmas),
  impl/Bounds.bend (time_ok, space_ok, hold, out_grow, out_sem, monotone
  bounds), impl/Floor.bend (of_sem, of_out, of_time), PROOF.bend.
  `--verdict` works in the sandbox now (kernel placed in ~/.bend/bendtt).

## Proof notes (how Bend proofs go)

- Law binders in LAWS.bend are affine (`for p`, `for d`): the law's def may
  use each once. So PROOF.bend restates each law with `+p`, `+d`, proves
  that, and the `L.name` def just forwards.
- A hypothesis used twice must be `for +h: P` and P must be Data: `Le` is
  declared `-> Data`.
- Rewrite `%e : P` with `e : {a == b}`: P is the CURRENT goal with `_` where
  b stands; the new goal has a there. (To replace a by b, use Equal.sym.)
- Definitions meant for proofs use projections (S.out(r)) on let-bound
  runs, not destructuring lets: then S.out(run.go(Then{..})) computes.
- T.time(p, n) = n + (steps(p, n) + grow(p, n)): forms + input cells +
  answer cells. T.run's own time is forms only (= S.work on the floor).

## One-core findings (lab, before the 04:37 cut)

- First touch of a 4 KB page costs ~10 us in this sandbox (pf/pf.c): fresh
  memory is dear, reuse is cheap. Allocation count matters less than peak.
- lab tools: own.sh FILE.c (peek/take per segment); pf/prof.c (SIGPROF
  sampler linked into emitted C: `clang -O2 -g -fno-pie -no-pie x.c
  pf/prof.c -lpthread -lm`); pf/rss (peak RSS, faults); counters patched
  into the runtime by awk (see pf/benchx_cnt.c) give calls per iteration.
- THE cost: in v0 `sem` and in lab X1/X2 `exec` the CODE argument is
  OWNED (own.sh: take=12 peek=0). Every match on a shared code node is
  span_fade (bump every field) + term_drop: 14 span_fade, 20 term_drop,
  19 rfc_bump per loop iteration, ~250 ns. Data misses are not the cost
  (same time on a 100-cell input). Atomics are only ~20% of it.
- Why owned: the top call `exec(compile(p), d, ..)` has no later use of
  the code, so exec becomes its owner. Fix to try: keep a later reader
  (`done(exec(c, d), c)`), check with own.sh that exec peeks.
- Early exit works (lab X2: Whl/Opt/TwW, no counters, no rebuilt nodes):
  down 22 100000: 223 ms -> 11 ms; add 22 100000: 383 -> 27 ms.
- `bend -o` builds faster code than plain `clang -O2` on the emitted C
  (up 22: 432 vs 999 ms): always time the bend-built binary.
- bench.bend prints `ms EVAL show SHOW`; jobs up/down/add/map/dup/dbl/pong.

## Milestone 2 (one core fast, proved)

- Telomare.bend now ends with the fast evaluator: Path, Code, exec
  (borrowed code, owned data), Shape, compile (mk_both/mk_then/mk_if/
  mk_alt/mk_twice), done/go. T.one = go(code(compile(p)), d);
  many/gpu are still the same term (next: forking pexec).
- Fast.bend: comp_ok (exec(code(compile p), d, pairq c) == sem(p, d, c)),
  one_sem. PROOF.bend one/many/gpu go through X.one_sem + B.out_sem.
  `bend PROOF.bend --verdict` = ALL PROOFS CHECK.
- Why it is fast: (1) `done(exec(c, d), c)` keeps a later reader, so
  exec only peeks code; (2) Par/Swp split the input instead of sharing
  it, KR/KL move it; (3) Twice over If{path, step, Same} exits early.
- lab numbers, one core, v0 -> now (ms): pong 22 100: 1088 -> 219;
  up 22: 246 -> 123; down 22 100000: 218 -> 2; add 22 2000000:
  526 -> 102; map 8 12: 139 -> 20; dup 8 12: 135 -> 20; dbl 20: 77 -> 36.
- Proof idioms that cost time: a default arm in a proof does NOT split
  (list every constructor); match order must follow binder order;
  `%e : P` puts `_` where the RIGHT side of e stands in the goal.
- lab/tb.sh NAME builds bench_NAME from lab/NAME.bend and compares
  answers with v0; lab/Telomare.v0.bend is the old file.

## Milestone 3 (every core + gpu def, proved)

- Telomare.bend: Plan (PRun/PWalk1/PWalk2/PFork), weigh (one pass: weight
  in U32 capped at 65536, and the plan), pexec(code, plan, d, c): forks
  with a parallel let only at Par/Swp/Dup whose halves both weigh >=
  4096; everything under a PRun runs in `exec` (no parallel let).
  many = pgo(code(compile p), d); gpu = pgo!(...).
- Found: a fork costs ~6 us (4M forks = 25 s); a forking def run
  without forks is ~1.7x slower than exec; Nat arithmetic is unary
  (use U32); never recompute the plan per node.
- lab numbers one -> many (ms): map 12 10: 284 -> 43; map 10 12: 71 ->
  12; map 14 6: 81 -> 32; map 16 2: 48 -> 63 (program as big as the
  data: compile + plan dominate); sequential jobs: same as one.
- lab/pf/par4.txt is the text that went into Telomare.bend; lab/F3.bend
  the lab twin (tb.sh F3 many).

## Milestone 4 (front end + command + build.sh)

- Lang.bend: chars -> classes -> lex -> fuse -> parse (one stack machine,
  no mutual recursion) -> E -> to_f -> S.F; data notation (read_line,
  show, show_text). Main.bend: `telomare [one|many|gpu] [text] FILE`,
  session loop on a Nat fuel, stdin read in chunks (interactive).
- Syntax: same drop left right; (f, g) both; f g or f ; g then;
  if(t, p, q); twice(f); f ^ k (2^k times); f * n (n times); numbers,
  "strings", [lists] are constants; `name = expr` definitions; the
  program is `main` or the last definition; # comments.
- Bend traps met: string-literal patterns inside a big two-scrutinee
  match overflow the checker (classify words in a small def first);
  tuple patterns only in a single-scrutinee match; always run bend
  under `timeout`.
- examples/echo.tel, examples/sum.tel run on one, many, gpu.

## Milestone 5 (bounds, thresholds, docs)

- T.time and T.space now include forms(p) (the program is compiled once
  a run and held); PROOF.bend time/space adjusted; verdict OK.
- mk_twice no longer writes a walk out twice (Twice^k{Left} would be
  2^k path cells): twice_get -> Rep{Get{p}}.
- Forks: Par/Swp at weight >= 4096 both halves; Dup (shared input) at
  65536 (cap), because halves that share input fight over counts.
- Main.bend compiles once per session (T.go / T.pgo2 on the code).
- Bench.bend: jobs tree, lazy; `bound` mode; 6th arg = repeat count.
- Known and documented, not fixed: bounds double per round for steps
  that rebuild a pair (grow is blind to how a pair splits), and then
  overflow native Nat; left-nested Left/Right chains compile in
  quadratic time; `many` is slower on work that only looks heavy.

## Milestone 6 (early exit for any test)

- Twice over If{t, step, Same} (or If{t, Same, step}) now exits early for
  ANY test t, not only walks: shapes HWhenG/HUnlsG, nodes TwGW/TwGU,
  if_code; proofs if_code_ok, wheng_step, unlsg_step. Verdict OK.
  lab/t5.tel: 2^40 rounds with a million to do: 0.22 s.
- lab/Telomare.m5.bend, lab/Fast.m5.bend: the files before this step.

## Milestone 7 (bounds that compute) — DONE, gate green

(Second implementer from here on: took over after a cut, re-checked
everything: verdict green, build fine, numbers as claimed.)

- Problem was real: `bench bound add 6 10` (64 rounds!) died with "Nat
  past the largest immediate"; grow doubled per round, and steps/cells
  made 2^k calls for Twice^k.
- Now (Telomare.bend): Mask = W{k} | MN{k, l, r} (how often each part of
  the input is read); lin(f) = Lin{mask, gain}, size(out) <= msize(mask,
  d) + gain (Bounds.lin_ok). Both: madd; Br: mmax; Then after Left/Right:
  mask nested; else lseq (mscale by maxw). grow(f, n) = n*maxw + gain.
  steps(f) has no n (1 + 2 steps(p) at Twice). cells at Twice: one call at
  max(n, grow(p, n)). time = forms + n + steps + grow; space = forms +
  cells.
- Proof pieces: Order.bend (assoc, comm, swap4, dist_le/ge, mul_l/r, all
  as Le, no rewriting), Bounds.bend (msize, w1, matom, pat2/pat4/scl,
  madd_ok, mmax_l/r, mscale_ok, msize_le, nest_l/r, chain, gen, thn,
  lin_ok, grow_mono, cells_mono, out_grow, time_ok, space_ok).
- Bend proof facts learned: lets in defs unfold in proofs; matching a
  constructor in a proof refines hypotheses too (thn); a helper lemma that
  takes the IHs as arguments replaces mutual recursion (gen, chain).
- Numbers (bench bound): add 22 2000000: time 5.4e7, space 3.1e7; add 32
  10: 5.2e10 / 2.6e10; map 12 12: 2.1e8 / 5.1e10; dbl 20: still overflows
  (its answer IS 2^(2^20) cells as a tree: legit).
- Old files: lab/m7/old/. Lab mirror (Spec, LAWS, PROOF, impl/*) in lab/m7.

## After milestone 7: the command checked (second implementer)

- FIXED Lang.show: a pair inside `(.., 0)` wrappers printed its closing
  text in the wrong order: ((1,2),0) showed as "((1, 2, 0))" (wrong, and
  unreadable). Now "((1, 2), 0)".
- FIXED Main.begin: /dev/stdin was opened with IO.try before the first
  answer, so a run with stdin unopenable died ("No such device or
  address") even for programs that need no input. Now: if stdin cannot be
  opened, the session has no more lines (LAWS session on []).
- lab/cmd/Fuzz.bend + fuzz.sh SEED COUNT: random programs (all forms, ^,
  *, ;, numbers, lists) printed in Telomare text, run through the command
  on one/many/gpu, compared with S.mean; every shown answer read back.
  Seeds 1-5: 3594 runs, 0 failures (after the show fix).

## The OpenCL route (second implementer) — DONE

The command's `gpu` mode reaches this machine's card (RX 580) and would
reach an NVIDIA card the same way: OpenCL, loaded with dlopen at run time
(no link flag, no header: impl/gpu.c declares what it uses). T.gpu (the
law's) is unchanged: T.pgo!, pure Bend, proved, never run on a GPU.
Docs: impl/GPU.md (both routes, NVIDIA commands), MEASURED.md s5 (numbers,
stated size), GUIDE s2/s9 (when to pick gpu), example impl/examples/pingpong.tel.

- impl/Gpu.bend: G.drive(code, plan, d, c) runs as T.pexec, and where
  T.pexec would fork it collects the whole tree of forks below (collect,
  mirroring pexec), flattens its leaves into jobs (T.Code, datum, cond)
  and calls the effect Gpu.run(jobs) -> IO(answers | []). [] = no GPU,
  or a lane ran out of room: then the tree runs on the cores (cpu =
  T.pexec).
- Offload rule G.wide (lazy chain wide1/wide2/wide3): >= 2048 leaves AND
  est work >= 2^28 (G.est: forms, loops x2 per level, capped 2^30) AND
  jobs' input size (as trees, capped walk `sz`) < work/64. Calibrated:
  spin 10 16 (1024 jobs) lost on the GPU (675 vs 420); spin 12 12 (2^27)
  lost (init); lab/gpu/cmd/wide.tel (82M answer cells) lost 4.7 s vs 2.2.
  All three now stay on the cores.
- impl/gpu.c (808 lines C, the only foreign code): OpenCL kernel = an
  interpreter of T.exec over T.Code, one lane per job, per-lane arenas
  (interleaved), Cheney GC per lane, explicit stack (256 frames),
  fuel-limited launches resumed until done; pack + emit kernels compact
  answers; host hash-conses code, shares input data, builds answer terms
  with rfc counts (linear count pass + reverse build, walk for shared).
  LOCAL_CODE variant copies code+paths to local memory when they fit.
  Memory: L and R each <= min(global/4, maxalloc, 2^28 cells); K = cells a
  half per lane in [1024, 2^22], else bail. Env: TELOMARE_GPU_VERBOSE=1
  (phases), TELOMARE_GPU_ROOM=n (tests: small lanes).
- Ownership guard: drive's catch-all goes through `cpu` (a def) so
  T.exec/T.pexec stay borrowing. Check after any change:
  `bend Main.bend -o lab/gpu/own/main.c; bash lab/own.sh lab/gpu/own/main.c`
  -> Telomare_exec peek=18 take=2, Telomare_pexec peek=34 take=6. (OK at end.)
- impl/Main.bend: answer is IO; chip 3 (gpu) -> G.drive. bench: `cl` chip.
- Measured: lab/gpu/measure.sh -> lab/gpu/measure-1.txt (MEASURED s1, s5).
- Tests: lab/gpu/fz/mk.sh builds telomare-all (G.wide True, drive's
  catch-all offloaded too, CID names re-mangled for the lab path, drive's
  c made +c: see quirk); lab/gpu/fz/fuzz.sh SEED COUNT. Seeds 1-8 (2194),
  11-13 with TELOMARE_GPU_ROOM=200 (897), 21 (100): 3191 cases, 0 fail,
  all answered on the GPU. lab/cmd/fuzz.sh 31 200 (production one/many/
  gpu): 600 ok, 0 fail.
- BEND QUIRK: in the lab copy, drive with borrowed `c: Bool` whose
  catch-all did `offload(True{}, JLeaf{Job{f, d, c}}, f, m, d, c)` compiled
  without complaint but never performed the Gpu.run effect (answers still
  right, from the cores). With `+c` it works. Production never puts a
  borrowed binder into a job and passes it on (fork has +c); the GPU is
  seen to run in production (bench cl, pingpong.tel with VERBOSE).
- Not done: answer build on the host costs ~30 ns a cell (alloc + count +
  io_node, memory-bound); a GPU-side post-order pack would cut it. Trees
  with big inputs are kept on the cores instead.

## Next

Everything README asks for is delivered. Gate at the end of the second
implementer's work: `bend PROOF.bend --verdict` and impl/build.sh (see
the result just below).
Result (2026-12-04 18:18): ALL PROOFS CHECK; impl/build.sh check built
both binaries from scratch; sum.tel and pingpong.tel give the same lines
on one, many and gpu (pingpong's tree went to the GPU: 4096 jobs).

Open (cannot be closed here): T.gpu has never run on a GPU (no CUDA
machine); the command's OpenCL route has never run on an NVIDIA card.
impl/GPU.md has the commands. Possible work: GPU-side post-order pack so
answers build in one pass; per-job fallback instead of whole-tree
fallback when one lane runs out of room.

## Ideas not done

- general (non-path) tests in early-exit loops; Then-reassociation;
  constant folding of closed pieces; T.run with sized data (S.size at
  every leaf is slow, but T.run is the counted reference, not a chip).
