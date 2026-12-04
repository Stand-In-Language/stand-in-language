# Telomare's laws.
#
# Telomare is a language whose every program ends, within a time and a
# space known before it runs, and answers the same on one core, on many
# and on a GPU. These laws say that and no more. The language itself, its
# syntax and everything else it can say, is the implementation's.
#
# The implementation, impl/Telomare.bend, gives:
#   T.Program       a program: one the language accepts. There are no
#                   others: what does not always end is not a program.
#   T.run(p, d)     the run of p on d, on one core, counted: its answer,
#                   its steps and its cells (S.Run).
#   T.time(p, n)    the most steps p takes on an input of size n.
#   T.space(p, n)   the most cells p holds on an input of size n.
#   T.one(p, d)     p's answer on d, on one core.
#   T.many(p, d)    the same on every core.
#   T.gpu(p, d)     the same on the GPU.
#   T.of(f)         the program that is the floor's function f (Spec.bend).
#
# The human owns this file and Spec.bend. PROOF.bend proves the laws; a law
# that turns out false is reported, not reworded.

import Base
import ./Spec.bend as S
import ./impl/Telomare.bend as T

# LAW (total): every program answers every input. Bend proves this of
# nothing that might not end, and `--verdict` of nothing that leans on
# @unsafe or foreign code: so the proof is one line, and what it settles
# is that T.run is such a function.
law total:
  for p: T.Program
  for d: S.D
  exs r: S.Run
  {T.run(p, d) == r : S.Run}

# LAW (time): a run takes no more steps than the bound, which is known
# from the program and the size of its input, before it runs.
law time:
  for p: T.Program
  for d: S.D
  {Nat.is_le(S.time(T.run(p, d)), T.time(p, S.size(d))) == True{} : Bool}

# LAW (space): nor holds more cells.
law space:
  for p: T.Program
  for d: S.D
  {Nat.is_le(S.space(T.run(p, d)), T.space(p, S.size(d))) == True{} : Bool}

# LAW (floor): the language can say at least the floor, and means by it
# what the floor means.
law floor:
  for f: S.F
  for d: S.D
  {S.out(T.run(T.of(f), d)) == S.mean(f, d) : S.D}

# LAW (honest time): steps are not counted short: a run of a floor function
# takes at least the floor's work.
law honest_time:
  for f: S.F
  for d: S.D
  {Nat.is_le(S.work(f, d), S.time(T.run(T.of(f), d))) == True{} : Bool}

# LAW (honest space): nor cells: a run holds at least its answer.
law honest_space:
  for p: T.Program
  for d: S.D
  {Nat.is_le(S.size(S.out(T.run(p, d))), S.space(T.run(p, d))) == True{} : Bool}

# LAW (one core, many, the GPU): a program answers the same wherever it
# runs.
law one:
  for p: T.Program
  for d: S.D
  {T.one(p, d) == S.out(T.run(p, d)) : S.D}

law many:
  for p: T.Program
  for d: S.D
  {T.many(p, d) == S.out(T.run(p, d)) : S.D}

law gpu:
  for p: T.Program
  for d: S.D
  {T.gpu(p, d) == S.out(T.run(p, d)) : S.D}

# The only effect is being called again (a definition, not a law). The
# world calls a program on the atom. An answer (show, state) is shown, and
# while its state is a pair the program is called on (the next input,
# state). The atom for an answer, or for a state, ends it.
def session.go(inputs: List<&2, S.D>, +p: T.Program, answer: S.D) -> List<&2, S.D>:
  match inputs:
    case Nil{}:
      match answer:
        case S.Atom{}:
          []
        case S.Pair{show, state}:
          [show]
    case Con{input, rest}:
      match answer:
        case S.Atom{}:
          []
        case S.Pair{show, state}:
          match state:
            case S.Atom{}:
              [show]
            case S.Pair{a, b}:
              show <> session.go(rest, p, T.one(p, S.Pair{input, S.Pair{a, b}}))

# What a program shows, given the inputs the world has for it.
def session(+p: T.Program, inputs: List<&2, S.D>) -> List<&2, S.D>:
  session.go(inputs, p, T.one(p, S.Atom{}))

# MEASURED (Bend cannot say these; the judge times them, on programs the
# implementation has not seen):
# - Bounds are real: a run takes no more than a stated number of seconds
#   for each step of T.time, and of bytes for each cell of T.space.
# - More chips, less time: on work that splits evenly (Both, nested), past
#   a stated size, T.many takes no longer than T.one, and T.gpu no longer
#   than T.many.
# - Faster than what there was: T.one beats the Telomare of the `bend`
#   branch, and of `master`, on the same functions.
