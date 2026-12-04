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

## 1. Seconds for each step of T.time

**Stated: 1e-7 s (100 ns) for each step of `T.time(p, n)`, plus 5 ms for
a process to start.** For `T.one`, `T.many` and `T.gpu` alike.

`T.time(p, n) = forms(p) + n + steps(p, n) + grow(p, n)`: the program's own
size (it is compiled once a run), the input, the forms gone through, the
answer.

Measured, one core:

| job | T.time | ms | ns per step |
|---|---|---|---|
| `up 20 0` | 5 242 902 | 31 | 5.9 |
| `up 22 0` | 20 971 544 | 137 | 6.5 |
| `down 22 1000000` | 18 777 242 | 22 | 1.2 |
| `dup 16 0` | 132 645 862 | 38 | 0.3 |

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

The bound itself is sound but can be far above the truth: `grow` does not
know how a pair's size splits between its halves, so a loop whose step
rebuilds a pair (`add`, `pong`, `dbl`) gets a bound that doubles every
round. For such programs with large k the number is astronomical, and
computing it natively stops with Bend's "Nat past the largest immediate"
(a native Nat holds 2^48). The law holds (proved), and says little there.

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

**GPU: not measured.** This machine's card cannot run Bend's `!` (section
5), so `T.gpu` ran on the cores, where it is `T.many` to within noise
(third column). "The GPU no slower than every core" is therefore open:
impl/GPU.md has the commands that measure it on an NVIDIA machine.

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

## 5. The GPU route: why none for this card

Tried first, as asked: a route that runs both on this machine's Radeon
RX 580 and on an NVIDIA CUDA machine, which means OpenCL (the card's
driver here is Mesa's rusticl, OpenCL 3.1, seen only with
`RUSTICL_ENABLE=radeonsi`). Found none worth having:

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
   dialect, and 21 host functions drive the device. An OpenCL route is a
   third dialect of that runtime plus a new driver, maintained against
   every Bend release, all of it code outside Bend.
4. The work is the wrong kind. A Telomare run chases pointers through a
   tree and counts references; Bend's own guide says such divergent work
   stays faster on the CPU. Even on the cores a fork pays only for wide
   trees of heavy halves (section 3).

So the CUDA route was made ready instead: `T.gpu` is the forking
evaluator called with `!` (pure Bend, proved equal to `T.run`'s answer),
the command's `gpu` goes through the same code, and impl/GPU.md has the
exact commands for an NVIDIA machine. Nothing outside Bend is relied on
for any chip.
