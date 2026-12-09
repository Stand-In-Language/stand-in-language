# The GPU

There are two GPU routes, for two different things.

- **The command's `gpu`** (`impl/bin/telomare gpu FILE`, and `bench cl`):
  OpenCL. It runs on this machine's AMD Radeon RX 580, and it is meant to
  run the same way on an NVIDIA card, whose driver ships OpenCL. It was
  built and measured here (impl/MEASURED.md, section 5). It has **not**
  been run on an NVIDIA card: there was none.
- **`T.gpu`**, the function the laws name: `T.pgo!(T.code(T.compile(p)), d)`,
  the forking evaluator (`T.pexec`, the one `T.many` runs) called with
  Bend's `!`. It is pure Bend and its answer is proved equal to `T.run`'s
  (`L.gpu` in PROOF.bend, by `gpu_sem` in impl/Fast.bend). Bend 2.0.39
  runs `!` on a GPU through CUDA only (Metal on macOS). On this machine it
  runs on the cores. **It has never run on a GPU.**

## The command's route, and the code outside Bend it relies on

`G.drive` (impl/Gpu.bend, Bend) runs the program as `T.pexec` would. Where
`T.pexec` would fork, it gathers the whole tree of forks below into a list
of jobs (a job: the compiled code of one leaf, its input, its condition),
and if the tree is wide and heavy enough (2048 jobs or more, about 2^28
forms of work or more estimated from the code, and inputs smaller than a
64th of that work: `G.wide`) it hands the
list to the effect `Gpu.run`. The answers come back in order and are put
together into the tree's answer in Bend. When the GPU cannot answer (no
OpenCL, no GPU device, a job that outgrows its lane's memory), `Gpu.run`
answers `[]` and the tree runs on the cores (`T.pexec`): the answer is the
same either way.

Code outside Bend: **impl/gpu.c**, C, one file, about 800 lines. It holds

- the OpenCL kernel's source (a string, compiled by the driver at run
  time): an interpreter of `T.exec` over `T.Code`, one GPU lane per job,
  each lane with its own memory for pairs (two halves, copied between when
  full) and its own stack. It runs in launches of bounded length until
  every lane is done; two small kernels then make the answers compact and
  copy them out;
- the host side: it turns the jobs (Bend terms) into flat arrays for the
  device (shared code and shared input are sent once), launches, and
  builds the answers back as Bend terms (`io_node`, counts set for
  shared cells).

At run time it needs **the system's OpenCL library** (`libOpenCL.so.1`, the
ICD loader) **and a vendor OpenCL driver** (here Mesa's rusticl; on NVIDIA,
NVIDIA's driver). It finds them with `dlopen` when the first wide tree
comes: nothing is linked when building, no OpenCL headers are needed, and
a machine without OpenCL runs the command as before, on the cores.
`RUSTICL_ENABLE=radeonsi` is set for the process if it is not set (rusticl
hides this card without it; other drivers ignore it).

`TELOMARE_GPU_VERBOSE=1` makes it say what it does on standard error:
the device, its memory, and for each hand-over the jobs, the memory each
lane got, and the time of each phase.

## Commands on an NVIDIA machine

What it needs: an NVIDIA card and driver with OpenCL (the `libOpenCL.so.1`
loader and NVIDIA's ICD: on most distributions the driver package or
`ocl-icd`); bend 2.0.39 and clang. For `T.gpu` through `!` also CUDA 12
or 13 at `$CUDA_HOME`, `/usr/local/cuda` or `/opt/cuda` (Bend's guide:
where it looks), and clang 19 or newer.

```
cd telomare

# 1. the proofs do not depend on the machine
bend PROOF.bend --verdict              # expect: ALL PROOFS CHECK

# 2. build (with CUDA present, each binary that uses `!` gets its GPU
#    program beside it: impl/bin/bench.gpu)
impl/build.sh

# 3. the command's route: is the card found?
TELOMARE_GPU_VERBOSE=1 impl/bin/bench cl spin 14 12
#    expect on standard error "gpu: <the card's name>", its memory, then
#    "gpu: 16384 jobs, ..." with phase times; on standard output the same
#    two lines as
impl/bin/bench many spin 14 12
#    (`pair`, then `34 16 2558703921`). If it says "gpu: no OpenCL" or
#    "gpu: no GPU device", the loader or the driver is missing; the answer
#    is still right (it ran on the cores).

# 4. the command
printf '3\n4\n100\n' | impl/bin/telomare gpu impl/examples/sum.tel
#    expect four lines: 0 3 7 107 (narrow work: it stays on the cores)
echo 20 | impl/bin/telomare gpu impl/examples/pingpong.tel
#    expect two lines, 0 and (4, 16), as with `many`, in about half the time

# 5. the size past which the GPU wins (fill in MEASURED.md section 5)
for k in 10 12 14 16; do for m in 10 12 14 16; do
  for chip in many cl; do
    echo "$chip spin $k $m: $(impl/bin/bench $chip spin $k $m 2>&1 | grep ms)"
  done
done; done
#    here (RX 580 against 16 threads of a Ryzen 7 3700X) the GPU is
#    faster from about 2^28 forms of work in 4096 jobs or more (MEASURED.md;
#    `cl` keeps lighter trees on the cores, so there it takes what `many` takes)

# 6. T.gpu through Bend's `!` (CUDA): the same answers
impl/bin/bench one  map 10 12
impl/bin/bench many map 10 12
impl/bin/bench gpu  map 10 12
#    expect the same two lines three times (`pair`, then `11 12 2558703921`)
impl/bin/bench gpu map 12 12 +RTS --gpu off    # `!` on the cores
impl/bin/bench gpu map 12 12 +RTS --gpu 4GB    # `!` on the card, heap capped at 4 GB
#    (a binary built without CUDA answers the second with
#    "bend: this binary has no CUDA or Metal GPU support")
```

`+RTS --gpu ...` and `+RTS --threads N` are Bend's own runtime options
(from `bend guide`); they go last on any command line of a Bend binary.

## What to expect

- **Answers: the same, on every route.** For `T.gpu` that is proved. For
  the command's OpenCL route it is tested, not proved (its interpreter is
  C): fuzzed here with every tree, however small, sent to the GPU
  (impl/lab/gpu/fz: 3191 random programs, no difference from the floor's
  answer), and the benchmark jobs give the same digests.
- **Speed of the command's route**: on wide, heavy work that keeps its
  data small, 1.3 to 4.5 times faster than `many` here (MEASURED.md,
  section 5); on anything else, what `many` takes. Each process pays
  about 100 ms to start OpenCL the first time it hands work over, and
  about 30 ns a pair to bring answers back (so trees whose inputs are
  large stay on the cores). An NVIDIA card should do better on the device
  part; the host part is the same.
- **Limits of the command's route.** A lane has 2^27 / lanes pairs a half
  of room (lanes: the jobs, up to a power of two; at 4096: 32768 pairs;
  less on a card with under 8 GB, at most 4 million) and
  256 frames of stack (frames nest as the program's forms nest, not as
  deep as the data). A job that needs more stops its lane, and the whole
  tree runs on the cores instead: right answer, time lost.
- **Speed of `T.gpu` through `!`: probably not better than `many`, except
  on very wide trees.** Bend's guide: "The GPU shines on uniform numeric
  work like mandelbrot or nbody; divergent work like n-queens stays faster
  on the CPU." Each GPU lane of Bend's has 2048 words of stack, so a very
  deep program inside a forked half may stop the run.

## If there is no card

Nothing changes in how anything is called. `impl/bin/telomare gpu FILE`
and `T.gpu` answer the same and run on the cores.
