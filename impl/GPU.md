# The GPU

`T.gpu(p, d)` is `T.pgo!(T.code(T.compile(p)), d)`: the forking evaluator
(`T.pexec`, the one `T.many` runs) called with Bend's `!`, which hands the
call and every parallel let under it to the GPU. It is pure Bend; its
answer is proved equal to `T.run`'s (`L.gpu` in PROOF.bend, by
`gpu_sem` in impl/Fast.bend). The command's `gpu` runs the same code.

Bend 2.0.39 runs `!` on the GPU through CUDA on Linux (Metal on macOS).
Without CUDA, as on the machine this was built on (an AMD Radeon RX 580),
the same binary runs `!` on the cores. Why no OpenCL route was built for
that card is in impl/MEASURED.md, section 5. **Nothing below has been run:
there was no NVIDIA machine.** What is known is what Bend's guide says and
what its emitted C shows.

## What an NVIDIA machine needs

- an NVIDIA card and driver;
- CUDA 12 or 13, at `$CUDA_HOME`, `/usr/local/cuda` or `/opt/cuda`
  (Bend's guide: these are where it looks);
- clang 19 or newer (a binary that uses `!` needs it), and bend 2.0.39.

## Commands

```
cd telomare

# 1. the proofs do not depend on the machine
bend PROOF.bend --verdict              # expect: ALL PROOFS CHECK

# 2. build: each binary that uses `!` gets its GPU program beside it
impl/build.sh
ls impl/bin/telomare.gpu impl/bin/bench.gpu
#    expect both files. They must stay beside the binaries. If they are
#    missing, bend did not find CUDA: check $CUDA_HOME.

# 3. same answers on every chip (the answer's kind and digest)
impl/bin/bench one  map 10 12
impl/bin/bench many map 10 12
impl/bin/bench gpu  map 10 12
#    expect the same two lines three times (`pair`, then `11 12 2558703921`),
#    then `ms EVAL show SHOW`, each chip its own EVAL

# 4. the command
printf '3\n4\n100\n' | impl/bin/telomare gpu impl/examples/sum.tel
#    expect four lines: 0 3 7 107

# 5. the measured law: T.gpu no slower than T.many, past a size
for k in 6 8 10 12 14; do
  for chip in one many gpu; do
    echo "$chip map $k 12: $(impl/bin/bench $chip map $k 12 2>&1 | grep ms)"
  done
done
#    on the build machine (16 threads): one 5 19 72 294 ms, many 2 4 13 46 ms
#    for k = 6 8 10 12. Fill in impl/MEASURED.md section 3 with the gpu column.

# 6. to see that `!` really left the cores, run it both ways
impl/bin/bench gpu map 12 12 +RTS --gpu off    # `!` on the cores (what this machine did)
impl/bin/bench gpu map 12 12 +RTS --gpu 4GB    # `!` on the card, its heap capped at 4 GB
#    (a binary built without CUDA answers the second with
#    "bend: this binary has no CUDA or Metal GPU support")
```

`+RTS --gpu ...` and `+RTS --threads N` are Bend's own runtime options
(from `bend guide`); they go last on any command line of a Bend binary.

## What to expect

- **Answers: the same.** That is the law, and it is proved for the Bend
  function. If the GPU run stops with a runtime error instead of an
  answer, see the limits below; a wrong answer would be a Bend bug.
- **Speed: probably not better than `many`, except on very wide trees.**
  Bend's guide: "The GPU shines on uniform numeric work like mandelbrot or
  nbody; divergent work like n-queens stays faster on the CPU." A Telomare
  run is divergent work: it walks a tree of code and a tree of data, and
  counts references. What goes to the GPU is what `many` forks: a `Both`
  whose two halves are both heavy (4096 forms as written; 65536 if they
  share their input). `map 12 12` makes 4095 such forks, `map 14 6` about
  two thousand. Programs that fork nothing (`up`, `add`, `pong`, `dbl`,
  any chain of steps) run where they would on `one`, and their `gpu` time
  should be their `one` time.
- **Limits to watch.** Each GPU lane has a small stack (2048 words in the
  emitted C, against 2 GiB on the host). The evaluator's calls nest as
  deep as the program's forms nest, not as deep as the data, so ordinary
  programs are far inside it; a very deep program (a number written out as
  a constant in the thousands, a `Then` chain thousands long) inside a
  forked half may run out and stop the run. The device heap is whatever
  `--gpu` allows.

## If there is no card

Nothing changes in how anything is called. `impl/bin/telomare gpu FILE`
and `T.gpu` answer the same and run on the cores.
