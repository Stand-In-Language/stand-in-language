# NEEDS — tools this sandbox lacks

## Lean: no longer needed

At first `bend FILE --verdict` could not run here (no Lean to build the
BendTT kernel). The kernel that bend 2.0.39 builds from its own
`bend2/bendtt.lean` was then placed in `~/.bend/bendtt/`, and
`bend PROOF.bend --verdict` works in this sandbox. Every "proved" in the
reports means: `bend PROOF.bend --verdict` printed `ALL PROOFS CHECK` here.

Nothing else was missing for the proofs.

## A CUDA machine

Bend's `!` needs CUDA on Linux, and this machine has an AMD card. See
impl/GPU.md for what was done instead and the commands for an NVIDIA
machine.
