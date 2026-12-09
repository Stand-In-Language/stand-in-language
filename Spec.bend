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
# writes them. A function of the floor is made of forms. On a datum d:
#   Same          d
#   Drop          the atom
#   Both{p, q}    (p d, q d): the halves need nothing of each other
#   Left, Right   a and b of (a, b); the atom of the atom
#   Then{p, q}    q (p d)
#   If{t, p, q}   p d where t d is a pair, q d where it is the atom
#   Twice{p}      p (p d)
#   Call{n}       what definition n answers on d (below)
# Twice is the only repetition: n of them, nested, repeat 2^n times, and
# stopping early is an If. So every function of the floor ends, and how
# long it can take shows in how it is written.
#
# CHANGED on the branch `call` (2026-12-06, on the owner's word: "add a
# call form to the floor"): Call is new, and with it F, which was the
# eight forms, is now a body together with the definitions it may call.
# The eight forms mean what they meant; a function with no definitions and
# no Call is a function of the floor as it was.
type Form is Data:
  Same{}
  Drop{}
  Both{+p: Form, +q: Form}
  Left{}
  Right{}
  Then{+p: Form, +q: Form}
  If{+t: Form, +p: Form, +q: Form}
  Twice{+p: Form}
  Call{+n: Nat}

# A function of the floor: its definitions, the newest first, and its
# body. Call{0n} in the body is the newest definition, Call{1n} the one
# before it, and so on; inside a definition, Call{0n} is the one just
# before that definition. So a definition calls only what was defined
# before it: nothing calls itself, and a call is written once however
# often it is used. A Call with no definition to go to answers the atom.
type F is Data:
  F{+defs: List<&2, Form>, +body: Form}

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

# What a form answers, among the definitions it may call.
def form(+defs: List<&2, Form>, f: Form, +d: D) -> D:
  match defs f:
    case ds Same{}:
      d
    case ds Drop{}:
      Atom{}
    case ds Both{p, q}:
      Pair{form(ds, p, d), form(ds, q, d)}
    case ds Left{}:
      left(d)
    case ds Right{}:
      right(d)
    case ds Then{p, q}:
      form(ds, q, form(ds, p, d))
    case ds If{t, p, q}:
      pick(D, form(ds, t, d), form(ds, p, d), form(ds, q, d))
    case ds Twice{+p}:
      form(ds, p, form(ds, p, d))
    case Nil{} Call{n}:
      Atom{}
    case Con{g, rest} Call{0n}:
      form(rest, g, d)
    case Con{g, rest} Call{1n+k}:
      form(rest, Call{k}, d)

# What a function of the floor answers.
def mean(f: F, +d: D) -> D:
  match f:
    case F{defs, body}:
      form(defs, body, d)

# The least a run of a form takes: one step for each form it goes through.
# A call is not a form gone through: it takes what its definition takes.
def toil(+defs: List<&2, Form>, f: Form, +d: D) -> Nat:
  match defs f:
    case ds Both{p, q}:
      1n+Nat.add(toil(ds, p, d), toil(ds, q, d))
    case ds Then{+p, q}:
      1n+Nat.add(toil(ds, p, d), toil(ds, q, form(ds, p, d)))
    case ds If{+t, p, q}:
      1n+Nat.add(toil(ds, t, d), pick(Nat, form(ds, t, d), toil(ds, p, d), toil(ds, q, d)))
    case ds Twice{+p}:
      1n+Nat.add(toil(ds, p, d), toil(ds, p, form(ds, p, d)))
    case Con{g, rest} Call{0n}:
      toil(rest, g, d)
    case Con{g, rest} Call{1n+k}:
      toil(rest, Call{k}, d)
    case ds other:
      1n

# The least a run of a function of the floor takes.
def work(f: F, +d: D) -> Nat:
  match f:
    case F{defs, body}:
      toil(defs, body, d)
