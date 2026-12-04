# MEASURED

The constants the measured laws need, and how they were measured.

Machine: Ryzen 7 3700X (8 cores, 16 threads), 31 GB, Radeon RX 580, Linux
6.18, inside the sandbox. Bend 2.0.39, binaries built by `bend -o`
(impl/build.sh). Times are of the evaluation alone unless said otherwise
(clock: `IO.now`, milliseconds), best of three; jobs shorter than a few
milliseconds were run 20 to 200 times over on fresh data and divided.

To repeat any line below:

```
impl/build.sh
impl/bin/bench one  up 22 0          # chip, job, k, m: prints the answer's digest, then `ms EVAL show SHOW`
impl/bin/bench many map 12 12
impl/bin/bench bound up 22 0         # size of the input, T.time and T.space at that size
impl/bin/bench many tree 6 1000 100  # a sixth argument: the job that many times over, total ms
impl/bin/bench cl spin 14 12         # the command's gpu (section 5); TELOMARE_GPU_VERBOSE=1 for its phases
```

The jobs are floor programs (impl/Bench.bend), sent through `T.of`:

| job | program | input |
|---|---|---|
| `up k` | `Twice^k{Both{Same, Drop}}` | atom |
| `down k m` | `Twice^k{If{Same, Left, Same}}` | the number m |
| `add k m` | `Twice^k{step}`, step = `If{Left, Both{Then{Left,Left}, Both{Right,Drop}}, Same}` | (m, 0) |
| `pong k m` | `Twice^k{If{Left, ..., Both{Right, Left}}}` (never idle) | (m, 0) |
| `dbl k` | `Twice^k{Both{Same, Same}}` | atom |
| `map k m` | a tree of 2^k `Both{Then{Left,..}, Then{Right,..}}`, leaves `Twice^m{step}` | a full tree of depth k, leaves (1000, 0) |
| `dup k m` | a tree of 2^k `Both{p, p}`, leaves `Twice^m{step}` | (1000, 0) |
| `tree k m` | as `map`, leaves `Twice^20{step}` | a full tree, leaves (m, 0), none shared |
| `lazy k m` | as `map k m` | a full tree of atoms (the loops have nothing to do) |
| `spin k m` | as `map`, leaves `Twice^m{If{Left, Both{Then{Left,Left}, Both{Right,Drop}}, Both{Right,Left}}}` (never idle) | a full tree of depth k, leaves (20, 0) |

## 1. Seconds for each step of T.time

**Stated: 1e-7 s (100 ns) for each step of `T.time(p, n)`, plus 5 ms for
a process to start.** For `T.one`, `T.many` and `T.gpu` alike.

`T.time(p, n) = forms(p) + n + steps(p) + grow(p, n)`: the program's own
size (it is compiled once a run), the input, the forms a run can go through
(a `Twice` counts its body twice; this does not depend on the input), and
a bound on the answer's size.

Measured, one core (T.time by `bench bound`, ms by `bench one`, best of
three):

| job | T.time | ms | ns per step |
|---|---|---|---|
| `up 20 0` | 5 242 902 | 32 | 6.1 |
| `up 22 0` | 20 971 544 | 132 | 6.3 |
| `down 22 1000000` | 18 777 242 | 25 | 1.3 |
| `dup 16 0` | 67 240 934 | 37 | 0.6 |
| `add 22 2000000` | 54 331 682 | 127 | 2.3 |
| `pong 22 100` | 50 331 884 | 217 | 4.3 |

`up` is the tightest of these: every counted step is run and every round
allocates. The margin to 100 ns is for what these jobs do not show:

- Fresh memory. The first touch of a 4 KB page costs up to 10 us in this
  sandbox (measured: impl/lab/pf/pf.c, 1 GiB touched page by page). A pair
  is 24 bytes, so a run that only allocates pays up to 60 ns a pair, and
  each pair made is at least one counted step.
- The program itself. Reading a program in (`T.of`, compile, plan) costs
  about 45 ns a form (`map 16 2`: about a million forms, 48 ms in all), and
  `forms(p)` is in the bound for that reason.

Known exception, not covered by the constant: a `Then` chain of thousands
of `Left`/`Right` nested to the left (`Then{Then{Then{Left, Left}, Left},
...}`) is fused in quadratic time. Nested to the right (as the language's
parser nests it) it is linear.

The bound is sound and, for loops, linear in the rounds: `grow` keeps, for
each part of the input, how many times the answer can hold it (a mask) and
how many new pairs it adds, so a loop whose step moves pairs around (`add`,
`pong`) gets a bound that grows by the step's gain each round, not one that
doubles. Where the answer itself is astronomically large as a tree, so is
the bound: `dbl 20 0`
(`Twice^20{Both{Same, Same}}`) makes a pair 2^20 deep whose halves are
shared, 2^(2^20) cells counted as a tree, and computing its bound natively
stops with Bend's "Nat past the largest immediate" (a native Nat holds
2^48). The law holds there (proved) and says little.

## 2. Bytes for each cell of T.space

**Stated: 32 bytes for each cell of `T.space(p, n)`, plus 8 MB.**

`T.space(p, n) = forms(p) + cells(p, n)`.

A held pair is 24 bytes here: a two-word node and a one-word count cell
(read off the C that Bend emits). Measured peak resident memory:

| job | T.space | peak RSS | bytes per cell |
|---|---|---|---|
| `up 22 0` (4.2 million pairs held) | 8 388 632 | 98 MB | 11.7 |
| `down 22 1000000` (a million pairs in) | 2 000 027 | 25 MB | 12.5 |
| `dup 16 0` (720 thousand forms) | 197 787 646 | 12 MB | 0.1 |
| an empty run | | 2 MB | |

`T.many` held the same (`map 12 12`: 97 MB on one core, 97 MB on sixteen).
RSS was read with `wait4` (impl/lab/pf/rss.c).

## 3. More chips

Evaluation only, ms, best of three:

| job | one | many (16 threads) | gpu (here: the same cores) |
|---|---|---|---|
| `map 6 12` (64 leaves) | 5 | 2 | 1 |
| `map 8 12` (256 leaves) | 19 | 4 | 4 |
| `map 10 12` | 72 | 13 | 13 |
| `map 12 12` | 294 | 46 | 45 |
| `map 14 6` (small leaves) | 86 | 35 | 37 |
| `dup 8 12` | 18 | 3 | 3 |
| `dup 12 12` | 290 | 45 | 45 |
| `dup 14 0` (leaves of one step) | 6 | 7 | 6 |
| `up 22 0` | 137 | 136 | 137 |
| `add 22 2000000` | 97 | 99 | 98 |
| `pong 22 100` | 223 | 218 | 220 |
| `dbl 20 0` | 37 | 37 | 36 |
| `down 22 100000` | 2 | 2 | 2 |

**Stated size: work that splits evenly into at least 64 halves, each
worth at least 50 us on one core (a thousand rounds of a small loop), so
at least about 4 ms in all. Past it `T.many` takes no longer than `T.one`:
2.5 times faster at 64 leaves, 4.7 at 256, 5.5 at 1024, 6.4 at 4096.**

Below that size `T.many` is `T.one` to within noise when nothing forks
(the rows from `up` down), because work that is not forked runs in the same
code as `T.one`.

What decides a fork is the program's text, not the data: a `Both` is
forked when both halves weigh at least 4096 forms as written (a `Twice`
doubles its body's weight), 65536 if the halves share their input. A fork
costs about 6 us (4 million forks: 25 s). So:

- few, big halves gain little: Bend's pool wants many tasks. `tree 1
  10000` (two halves of 0.65 ms): 1.3 ms on one, 1.1 to 1.6 on many;
  `tree 4 1000` (16 leaves): 1.07 ms against 0.84; `tree 6 1000`
  (64 leaves): 4.3 ms against 3.0.
- **work that looks heavy and is not is slower on `many`**: `lazy 12 12`
  (4096 loops that stop at once): 4 ms on one, 10 ms on many. The weight
  is read from the text and cannot see that the loops have nothing to do.

**`T.gpu` on a GPU: not measured.** This machine's card cannot run Bend's
`!` (section 5), so `T.gpu` ran on the cores, where it is `T.many` to
within noise (third column). "The GPU no slower than every core" is open
for `T.gpu`: impl/GPU.md has the commands that measure it on an NVIDIA
machine. The command's `gpu` does reach this card, through OpenCL: its
numbers and the size past which it wins are in section 5.

## 4. Faster than what there was

The two other implementations were not seen, so nothing is claimed
against them. What can be said is against the plain evaluator (`T.sem`,
which was `T.one` before the compiler was written; impl/lab/Telomare.v0.bend):

| job | plain (ms) | T.one now (ms) |
|---|---|---|
| `up 22 0` | 246 | 137 |
| `down 22 100000` | 218 | 2 |
| `add 22 2000000` | 526 | 97 |
| `pong 22 100` | 1088 | 223 |
| `dbl 20 0` | 77 | 37 |
| `map 8 12` | 139 | 19 |
| `dup 8 12` | 135 | 18 |

Through the command (the whole process, start to end, 4 million rounds
that each allocate): `main = (0 inc ^ 22, 0)` with `inc = (same, 0)` takes
155 to 170 ms on any chip, of which 2 ms is the process and the rest is
the run and the printing of the number 4194304.

Where the time went (found with a sampling profiler linked into the
emitted C, impl/lab/pf/prof.c, and call counters, impl/lab/pf/cnt.sh): in
the plain evaluator the program was owned by the evaluator, so every look
at a form took it apart and put it back (14 shared take-aparts and about
35 atomic count changes a round). Now the code is only read, data is moved
instead of shared where the program allows, and a guarded loop stops when
its guard fails.

## 5. The GPU

Two routes (impl/GPU.md): `T.gpu`, the law's, is Bend's `!` and needs
CUDA; the command's `gpu` is OpenCL and runs on this machine's Radeon
RX 580 (Mesa's rusticl, OpenCL 3.1, seen only with
`RUSTICL_ENABLE=radeonsi`; 8 GB, 2 GB a buffer, 64 KB local memory).

### Why `T.gpu` itself does not run on this card

The first route tried was to make Bend's `!` itself reach this card through
OpenCL. It is not worth having:

1. Bend's `!` compiles the whole emitted C program as one device kernel
   whose lanes share one heap with the host (CUDA managed memory, Metal
   shared buffers). `clinfo` on this card: no unified memory, shared
   virtual memory without atomics, 2 GiB for the largest allocation. The
   heap would be copied both ways around every `!` and held under 2 GiB.
2. The lanes hand work to each other through atomics and fences that must
   hold across the whole device. This driver offers 32-bit atomics with
   "relaxed, work-group scope" only. The hand-off cannot be written
   soundly on it.
3. It would not be a thin shim. The device side is Bend's runtime itself:
   286 places in the emitted C (13 thousand lines) switch on the device
   dialect, and 21 host functions drive the device. An OpenCL route there
   is a third dialect of that runtime plus a new driver, maintained
   against every Bend release.

So `T.gpu` stays the CUDA route (pure Bend, proved, never run on a GPU),
and the command got its own route instead: one that does not need Bend's
runtime on the device.

### The command's route

`G.drive` (impl/Gpu.bend) runs a program as `T.pexec` does, and hands each
wide tree of forks to impl/gpu.c as a list of jobs; the GPU runs one job a
lane with an interpreter of `T.exec`'s code, each lane with its own memory
(collected when full) and stack, and the answers are built back as Bend
data. What this costs, on top of the GPU's own run:

- about 100 ms, once a process, to open OpenCL and build the kernel (the
  very first run on a machine: about 230 ms);
- the jobs flattened and sent: about 10 ms for a few thousand jobs on
  small data;
- the answers brought back and built as Bend data: about 30 ns a pair
  (`map 12 12` sent to the GPU anyway: 4.1 million answer pairs, 40 ms to
  read and 130 ms to build, against 10 ms for the GPU to run it).

A GPU lane is slow (about 1 us a form: it waits on memory), so the GPU
wins by running thousands of them at once. Measured: `spin k m` is a tree
of 2^k leaves, each `Twice^m` of a step that moves a pair of small numbers
back and forth (never idle), on 21 pairs of input. Whole evaluation, ms,
best of three; `gpu` is `bench cl`, the command's route, start-up
included; a dash: not run.

| job | leaves | one | many | gpu |
|---|---|---|---|---|
| `spin 10 12` | 1024 | 237 | 29 | 29 (stays on the cores) |
| `spin 10 16` | 1024 | 3443 | 420 | 675 (sent; since then it stays: 439) |
| `spin 12 10` | 4096 | 224 | 33 | 34 (stays) |
| `spin 12 12` | 4096 | 854 | 109 | 108 (stays) |
| `spin 12 14` | 4096 | 3463 | 410 | 267 |
| `spin 12 16` | 4096 | 13779 | 1629 | 695 |
| `spin 13 12` | 8192 | - | 224 | 171 |
| `spin 14 10` | 16384 | - | 127 | 128 (stays) |
| `spin 14 12` | 16384 | - | 427 | 213 |
| `spin 14 14` | 16384 | - | 1586 | 356 |
| `spin 16 8` | 65536 | - | 194 | 212 (stays) |
| `spin 16 10` | 65536 | - | 509 | 389 |
| `spin 16 12` | 65536 | - | 1760 | 552 |

Through the command, the whole process (seconds): impl/examples/pingpong.tel
(4096 loops of 2^16 rounds on (20, 0)) takes 14.3 on `one`, 1.6 on `many`,
0.73 on `gpu`. A tree of 4096 loops each counting 20000 down
(impl/lab/gpu/cmd/wide.tel) takes 7.6, 2.2 and, when it was sent to the
GPU, 4.7: the GPU ran it in 0.2 s, and 82 million answer pairs took 3 s to
bring back. It now stays on the cores (2.5).

The jobs where nothing forks wide (`map`, `dup`, `lazy`, `up`, ...) stay
on the cores and take what `many` takes (`map 12 12`: 56 against 50;
`lazy 12 12`: 14 against 15; `up 22 0`: 129 against 130).

**Stated size for the command's `gpu`: a tree of at least 2048 forks'
leaves (4096 to be safe) on small data, with at least 2^28 forms of work in
all (about 0.2 s on every core here). Past it, `gpu` is faster than
`many`: 1.3 times at 8192 leaves of 2^12 rounds, 2.3 times at 4096 leaves
of 2^16, 4.5 times at 16384 leaves of 2^14.** Below it, and for data-heavy
work, the command keeps the work on the cores, so `gpu` takes what `many`
takes (to within 10%: `spin 16 8`, 212 against 194, is the walk over 65536
leaves that decides). The rule (`G.wide`): 2048 leaves or more, work
estimated from the code (forms, a loop counted at all its rounds) of 2^28
or more, and the leaves' inputs smaller than a 64th of that work, since
answers come back at 30 ns a pair and tend to be as big as inputs. The
rule reads the code, not the run: a loop that stops early is counted at
all its rounds, and a job whose data outgrows its lane's room (32768
pairs at 4096 leaves) sends the whole tree back to the cores, after the
time spent.

Answers: the same as the floor's on every job above (the digests), and on
3191 random programs run with every tree sent to the GPU, however small
(impl/lab/gpu/fz; 897 of them with lanes of only 200 cells a half, so
that they collect often). That is tested, not proved: the interpreter on
the GPU is C.

**`T.gpu` and "the GPU no slower than every core": open.** `T.gpu` runs
here on the cores, as `T.many` (section 3). On an NVIDIA machine the
commands in impl/GPU.md measure both routes.
