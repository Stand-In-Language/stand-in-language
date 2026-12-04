# Telomare: the implementation the laws are said of.
#
#   Program   what the language accepts, after it is read: the floor's eight
#             forms, with If split in two (below) so that only the branch
#             taken is ever run.
#   run       the counted run: answer, steps, cells.
#   time      the most steps, from the program and the size of its input.
#   space     the most cells.
#   one       the answer on one core.
#   many      the same on every core.
#   gpu       the same on the GPU.
#   of        the program that is a function of the floor.
#
# Nothing here is @unsafe or foreign, and nothing here does IO: the command
# (impl/Main.bend) is another file.

import Base
import ../Spec.bend as S

# A program
# ---------

# If{t, b} runs t, then b with t's answer as the condition; Br{p, q} is
# where a condition is used: p where it is a pair, q where it is the atom.
# The reader only ever writes If{t, Br{p, q}}: the floor's If{t, p, q}. A Br
# anywhere else sees the atom for a condition, so every term of this type is
# still a program: it ends, and it is bounded.
type Program is Data:
  Same{}
  Drop{}
  Both{+p: Program, +q: Program}
  Left{}
  Right{}
  Then{+p: Program, +q: Program}
  If{+t: Program, +b: Program}
  Br{+p: Program, +q: Program}
  Twice{+p: Program}

def of(f: S.F) -> Program:
  match f:
    case S.Same{}:
      Same{}
    case S.Drop{}:
      Drop{}
    case S.Both{p, q}:
      Both{of(p), of(q)}
    case S.Left{}:
      Left{}
    case S.Right{}:
      Right{}
    case S.Then{p, q}:
      Then{of(p), of(q)}
    case S.If{t, p, q}:
      If{of(t), Br{of(p), of(q)}}
    case S.Twice{p}:
      Twice{of(p)}

# What a program answers: d is the datum, c the condition.
def sem(+f: Program, +d: S.D, c: S.D) -> S.D:
  match f:
    case Same{}:
      d
    case Drop{}:
      S.Atom{}
    case Both{p, q}:
      S.Pair{sem(p, d, S.Atom{}), sem(q, d, S.Atom{})}
    case Left{}:
      S.left(d)
    case Right{}:
      S.right(d)
    case Then{p, q}:
      sem(q, sem(p, d, S.Atom{}), S.Atom{})
    case If{t, b}:
      sem(b, d, sem(t, d, S.Atom{}))
    case Br{p, q}:
      match c:
        case S.Atom{}:
          sem(q, d, S.Atom{})
        case S.Pair{x, y}:
          sem(p, d, S.Atom{})
    case Twice{p}:
      sem(p, sem(p, d, S.Atom{}), S.Atom{})

# The counted run
# ---------------

# Steps: one for each form gone through (a Br is part of its If). On a
# program of the floor this is exactly the floor's work.
#
# Cells: what is held at the most, each datum counted as the tree it is.
#   a leaf form holds its input;
#   Both holds what both halves hold, and the pair it makes: the halves
#     need nothing of each other, so they may run at once;
#   Then and Twice hold the more of their two runs;
#   If holds its input beside the test, then what the branch holds.
def run.go(+f: Program, +d: S.D, c: S.D) -> S.Run:
  match f:
    case Same{}:
      S.Run{d, 1n, S.size(d)}
    case Drop{}:
      S.Run{S.Atom{}, 1n, S.size(d)}
    case Both{p, q}:
      +rp = run.go(p, d, S.Atom{})
      +rq = run.go(q, d, S.Atom{})
      S.Run{S.Pair{S.out(rp), S.out(rq)},
        1n+Nat.add(S.time(rp), S.time(rq)),
        1n+Nat.add(S.space(rp), S.space(rq))}
    case Left{}:
      S.Run{S.left(d), 1n, S.size(d)}
    case Right{}:
      S.Run{S.right(d), 1n, S.size(d)}
    case Then{p, q}:
      +rp = run.go(p, d, S.Atom{})
      +rq = run.go(q, S.out(rp), S.Atom{})
      S.Run{S.out(rq),
        1n+Nat.add(S.time(rp), S.time(rq)),
        Nat.max(S.space(rp), S.space(rq))}
    case If{t, b}:
      +rt = run.go(t, d, S.Atom{})
      +rb = run.go(b, d, S.out(rt))
      S.Run{S.out(rb),
        1n+Nat.add(S.time(rt), S.time(rb)),
        Nat.max(Nat.add(S.size(d), S.space(rt)), S.space(rb))}
    case Br{p, q}:
      match c:
        case S.Atom{}:
          run.go(q, d, S.Atom{})
        case S.Pair{x, y}:
          run.go(p, d, S.Atom{})
    case Twice{p}:
      +r1 = run.go(p, d, S.Atom{})
      +r2 = run.go(p, S.out(r1), S.Atom{})
      S.Run{S.out(r2),
        1n+Nat.add(S.time(r1), S.time(r2)),
        Nat.max(S.space(r1), S.space(r2))}

def run(+p: Program, +d: S.D) -> S.Run:
  run.go(p, d, S.Atom{})

# Bounds
# ------

def dec(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# The most cells in the answer, on an input of n cells.
def grow(+f: Program, +n: Nat) -> Nat:
  match f:
    case Same{}:
      n
    case Drop{}:
      0n
    case Both{p, q}:
      1n+Nat.add(grow(p, n), grow(q, n))
    case Left{}:
      dec(n)
    case Right{}:
      dec(n)
    case Then{p, q}:
      grow(q, grow(p, n))
    case If{t, b}:
      grow(b, n)
    case Br{p, q}:
      Nat.max(grow(p, n), grow(q, n))
    case Twice{p}:
      grow(p, grow(p, n))

# The most forms gone through.
def steps(+f: Program, +n: Nat) -> Nat:
  match f:
    case Same{}:
      1n
    case Drop{}:
      1n
    case Both{p, q}:
      1n+Nat.add(steps(p, n), steps(q, n))
    case Left{}:
      1n
    case Right{}:
      1n
    case Then{p, q}:
      1n+Nat.add(steps(p, n), steps(q, grow(p, n)))
    case If{t, b}:
      1n+Nat.add(steps(t, n), steps(b, n))
    case Br{p, q}:
      Nat.max(steps(p, n), steps(q, n))
    case Twice{p}:
      1n+Nat.add(steps(p, n), steps(p, grow(p, n)))

# The most cells held.
def cells(+f: Program, +n: Nat) -> Nat:
  match f:
    case Same{}:
      n
    case Drop{}:
      n
    case Both{p, q}:
      1n+Nat.add(cells(p, n), cells(q, n))
    case Left{}:
      n
    case Right{}:
      n
    case Then{p, q}:
      Nat.max(cells(p, n), cells(q, grow(p, n)))
    case If{t, b}:
      Nat.max(Nat.add(n, cells(t, n)), cells(b, n))
    case Br{p, q}:
      Nat.max(cells(p, n), cells(q, n))
    case Twice{p}:
      Nat.max(cells(p, n), cells(p, grow(p, n)))

# The time bound counts more than the forms: the n cells of the input, which
# are taken in (and freed, where the program drops them), and the cells of
# the answer, which are given out. The floor's work counts neither, and a
# real run pays for both.
def time(+p: Program, +n: Nat) -> Nat:
  Nat.add(n, Nat.add(steps(p, n), grow(p, n)))

def space(+p: Program, +n: Nat) -> Nat:
  cells(p, n)

# The three chips
# ---------------

def one(+p: Program, +d: S.D) -> S.D:
  sem(p, d, S.Atom{})

def many(+p: Program, +d: S.D) -> S.D:
  sem(p, d, S.Atom{})

def gpu(+p: Program, +d: S.D) -> S.D:
  sem(p, d, S.Atom{})
