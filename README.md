# Telomare, from its laws

Telomare is a language whose every program ends, within a time and a space
known before it runs, and answers the same on one core, on many and on a
GPU. This repository holds the laws that say so, in Bend 2, and an
implementation built from them and from nothing else.

- `Spec.bend`: the words the laws use. Data (one atom, one pair), a run
  (answer, steps, cells), and the floor: eight functions on data that every
  Telomare can express.
- `LAWS.bend`: the laws, over the implementation's own names.
- `impl/`: the implementation. `PROOF.bend`, beside the laws: its proofs.
- `flake.nix`: the Bend the laws are checked with (`nix build .#bend`).

`Spec.bend`, `LAWS.bend` and this file are the human's. Nothing else may
change them.

## The laws

Proved in Bend (`bend PROOF.bend --verdict` is the gate; a check without
`--verdict` is not a proof):

| Law | What it says |
|---|---|
| `total` | Every program answers every input. |
| `time` | A run takes no more steps than a bound known from the program and the size of its input. |
| `space` | Nor holds more cells. |
| `floor` | The language can say at least the floor, and means by it what the floor means. |
| `honest_time` | Steps are not counted short. |
| `honest_space` | Nor cells. |
| `one`, `many`, `gpu` | A program answers the same on one core, on every core and on the GPU. |

Measured, because Bend cannot say them (the judge times them, on programs
the implementation has not seen):

- **Bounds are real.** A run takes no more than a stated number of seconds
  for each step of its time bound, and of bytes for each cell of its space
  bound.
- **More chips, less time.** On work that splits evenly, past a stated
  size, every core is no slower than one, and the GPU no slower than every
  core.
- **Faster than what there was.** On one core it beats the Telomare of the
  `bend` branch, and of `master`, on the same functions.

Effects are not a law but a definition (`session`, in `LAWS.bend`): a
program does nothing to the world but answer, and the world calls it again
with its own state and the next input.

## What the laws leave open

Everything else. The syntax, the types if any, functions as values,
recursion beyond the floor's doubling, how a program is refused and what it
is told, how bounds are found: the implementation designs them. The laws
only hold it to this: whatever it accepts as a program is total and
bounded, and the floor is inside it.

## For the implementer

You are given the laws and Bend, and you design and build the language.

Deliver, all under `impl/` except the proofs:

1. `impl/Telomare.bend`, with the names `LAWS.bend` asks for: the type
   `Program`, and `run`, `time`, `space`, `one`, `many`, `gpu`, `of`.
2. `PROOF.bend` at the root: a proof of each law. A law you could not
   prove stays open; say which, and what you tested instead.
3. Your language: a syntax of your own, a guide to it (`impl/GUIDE.md`),
   and a command that takes a program file and runs it as a session, lines
   in, shown answers out. `impl/build.sh` builds it; keep shell thin, the
   logic in Bend.
4. `impl/MEASURED.md`: the constants the measured laws need (seconds per
   step, bytes per cell, the size past which more chips win), and how you
   measured them.

Order: one core first, then every core, then the GPU. Speed counts: the
third measured law is judged against two existing implementations.

Rules:

- Work only in `impl/` and `PROOF.bend`. Read nothing outside this
  repository except Bend's own guide and library (`bend guide`, `bend
  base`).
- No `@unsafe` and no foreign code behind anything a law names.
- No network, no push, no rented machines, nothing deleted outside
  `impl/`.
- Report what is proved, what is only tested and what failed, as it is.
