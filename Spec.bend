import Base

# The words Telomare's laws are said in. None of this is syntax: how a
# program is written, and what more the language can say, is the
# implementation's to choose.

# Data is one atom and one pair. A program's input, its answer and its
# state are all data, and nothing else is.
type D is Data:
  Atom{}
  Pair{+a: D, +b: D}

# How big a datum is: its pairs. A bound is a function of this alone.
def size(d: D) -> Nat:
  match d:
    case Atom{}:
      0n
    case Pair{a, b}:
      1n+Nat.add(size(a), size(b))

# A run: the answer, the steps it took, and the cells it held when it held
# the most.
type Run is Data:
  Run{+out: D, +time: Nat, +space: Nat}

def out(r: Run) -> D:
  match r:
    case Run{o, t, s}:
      o

def time(r: Run) -> Nat:
  match r:
    case Run{o, t, s}:
      t

def space(r: Run) -> Nat:
  match r:
    case Run{o, t, s}:
      s

# The floor: the functions on data every Telomare can express, however it
# writes them. On a datum d:
#   Same          d
#   Drop          the atom
#   Both{p, q}    (p d, q d): the halves need nothing of each other
#   Left, Right   a and b of (a, b); the atom of the atom
#   Then{p, q}    q (p d)
#   If{t, p, q}   p d where t d is a pair, q d where it is the atom
#   Twice{p}      p (p d)
# Twice is the only repetition: n of them, nested, repeat 2^n times, and
# stopping early is an If. So every function of the floor ends, and how
# long it can take shows in how it is written.
type F is Data:
  Same{}
  Drop{}
  Both{+p: F, +q: F}
  Left{}
  Right{}
  Then{+p: F, +q: F}
  If{+t: F, +p: F, +q: F}
  Twice{+p: F}

def left(d: D) -> D:
  match d:
    case Atom{}:
      Atom{}
    case Pair{a, b}:
      a

def right(d: D) -> D:
  match d:
    case Atom{}:
      Atom{}
    case Pair{a, b}:
      b

# x where c is a pair, y where it is the atom.
def pick(-A: Data, c: D, x: A, y: A) -> A:
  match c:
    case Atom{}:
      y
    case Pair{a, b}:
      x

# What a function of the floor answers.
def mean(f: F, +d: D) -> D:
  match f:
    case Same{}:
      d
    case Drop{}:
      Atom{}
    case Both{p, q}:
      Pair{mean(p, d), mean(q, d)}
    case Left{}:
      left(d)
    case Right{}:
      right(d)
    case Then{p, q}:
      mean(q, mean(p, d))
    case If{t, p, q}:
      pick(D, mean(t, d), mean(p, d), mean(q, d))
    case Twice{+p}:
      mean(p, mean(p, d))

# The least a run of it takes: one step for each form it goes through.
def work(f: F, +d: D) -> Nat:
  match f:
    case Both{p, q}:
      1n+Nat.add(work(p, d), work(q, d))
    case Then{+p, q}:
      1n+Nat.add(work(p, d), work(q, mean(p, d)))
    case If{+t, p, q}:
      1n+Nat.add(work(t, d), pick(Nat, mean(t, d), work(p, d), work(q, d)))
    case Twice{+p}:
      1n+Nat.add(work(p, d), work(p, mean(p, d)))
    case _:
      1n
