# NEEDS — tools this sandbox lacks

## An NVIDIA machine (still missing)

Bend's `!` reaches a GPU through CUDA on Linux, and this machine's card is
an AMD Radeon RX 580. So `T.gpu`, the GPU function the laws name, was
built and run on the cores only: it never ran on a GPU, and "the GPU no
slower than every core" is open for it. The command's `gpu` goes through
OpenCL instead, and that ran on this card (impl/MEASURED.md, section 5);
it was never run on an NVIDIA card either. impl/GPU.md has the exact
commands for an NVIDIA machine, for both routes.

The OpenCL route needed nothing installed: the sandbox has Mesa's rusticl
and an OpenCL loader (`/toolbox/lib/libOpenCL.so.1` is among the places it
looks). No OpenCL headers were needed: impl/gpu.c declares what it uses.

## A profiler (worked around)

No perf, gdb or valgrind here. A sampling profiler (impl/lab/pf/prof.c,
SIGPROF, linked into the C that Bend emits) and call counters patched into
that C (impl/lab/pf/cnt.sh) did the job. Both are lab tools: nothing built
by impl/build.sh uses them.

## Lean (no longer needed)

At first `bend FILE --verdict` could not run here (no Lean to build the
BendTT kernel). The kernel that bend 2.0.39 builds from its own
`bend2/bendtt.lean` was then placed in `~/.bend/bendtt/`, and
`bend PROOF.bend --verdict` works in this sandbox. Every "proved" in the
reports means: `bend PROOF.bend --verdict` printed `ALL PROOFS CHECK` here.

## The two other implementations (not given)

The third measured law compares with the Telomare of the `bend` branch and
of `master`. Neither is in this repository, so nothing was measured against
them; impl/MEASURED.md, section 4, gives this implementation's own numbers.
