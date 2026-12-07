# Link: a function of the floor with its calls kept as calls.
#
# T.of (impl/Telomare.bend) writes every call out, so a definition used a
# thousand times is a thousand copies: right, and the laws are said of it,
# but too big to run where code is shared. Here a function is linked
# instead: each definition once, a call a jump to it.
#
#   link(f)      f's definitions and body, linked
#   go(l, d)     what linked code answers on d
#   run(f, d)    go(link(f), d)
#
# impl/Linked.bend proves run(f, d) is S.mean(f, d): what T.one(T.of(f), d)
# answers too (the laws `floor` and `one`).
#
# A part with no call in it is handed whole to tel-laws' own compiler
# (T.compile) and runs as T.exec runs it: walks fused, pairs split, loops
# left at the first test that fails. Only the forms between a function's
# root and its calls are run here, one by one. A doubling of
# `If{t, p, Same}` with a call inside is left early too: each half is run
# only while the test holds.
#
# Nothing here is @unsafe or foreign.

import Base
import ../Spec.bend as S
import ./Telomare.bend as T

# Linked code.
#   KFlat{co}    a part with no call, compiled
#   KBoth, KThen, KTwice   as the floor's
#   KIf{t, b}    b, with what t answers for its condition
#   KBr{p, q}    where a condition is used: p where it is a pair, q where
#                it is the atom
#   KOpt{p}      p where the condition is a pair, the datum itself where it
#                is the atom
#   KTwG{t, o}   o with the condition true, then o again with what t
#                answers of the result for its condition
#   KCall{n}     definition n
type K is Data:
  KFlat{+co: T.Code}
  KBoth{+p: K, +q: K}
  KThen{+p: K, +q: K}
  KIf{+t: K, +b: K}
  KBr{+p: K, +q: K}
  KOpt{+p: K}
  KTwice{+p: K}
  KTwG{+t: K, +o: K}
  KCall{+n: Nat}

def yes() -> S.D:
  S.Pair{S.Atom{}, S.Atom{}}

# What linked code answers: ks its definitions (newest first), d the
# datum, c the condition.
def kev(+ks: List<&2, K>, +k: K, +d: S.D, c: S.D) -> S.D:
  match ks k:
    case ks KFlat{co}:
      T.go(co, d)
    case ks KBoth{p, q}:
      S.Pair{kev(ks, p, d, S.Atom{}), kev(ks, q, d, S.Atom{})}
    case ks KThen{p, q}:
      kev(ks, q, kev(ks, p, d, S.Atom{}), S.Atom{})
    case ks KIf{t, b}:
      kev(ks, b, d, kev(ks, t, d, S.Atom{}))
    case ks KBr{p, q}:
      match c:
        case S.Atom{}:
          kev(ks, q, d, S.Atom{})
        case S.Pair{x, y}:
          kev(ks, p, d, S.Atom{})
    case ks KOpt{p}:
      match c:
        case S.Atom{}:
          d
        case S.Pair{x, y}:
          kev(ks, p, d, S.Atom{})
    case ks KTwice{p}:
      kev(ks, p, kev(ks, p, d, S.Atom{}), S.Atom{})
    case ks KTwG{t, o}:
      +d1 = kev(ks, o, d, yes())
      kev(ks, o, d1, kev(ks, t, d1, S.Atom{}))
    case Nil{} KCall{n}:
      S.Atom{}
    case Con{g, rest} KCall{0n}:
      kev(rest, g, d, S.Atom{})
    case Con{g, rest} KCall{1n+j}:
      kev(rest, KCall{j}, d, S.Atom{})

# Linking
# -------

# A form, linked so far: with no call in it (a program of tel-laws, not
# yet compiled); or linked code; or `If{t, x', Same}` doubled some times,
# where x is the code that runs once the test is known to hold.
type Lk is Data:
  LPure{+p: T.Program}
  LGlue{+k: K}
  LWhen{+t: K, +x: K}

def fin(l: Lk) -> K:
  match l:
    case LPure{p}:
      KFlat{T.code(T.compile(p))}
    case LGlue{k}:
      k
    case LWhen{t, x}:
      KIf{t, KOpt{x}}

def both(a: Lk, b: Lk) -> Lk:
  match a b:
    case LPure{x} LPure{y}:
      LPure{T.Both{x, y}}
    case LPure{x} LGlue{k}:
      LGlue{KBoth{fin(LPure{x}), k}}
    case LPure{x} LWhen{t, o}:
      LGlue{KBoth{fin(LPure{x}), fin(LWhen{t, o})}}
    case LGlue{j} LPure{y}:
      LGlue{KBoth{j, fin(LPure{y})}}
    case LGlue{j} LGlue{k}:
      LGlue{KBoth{j, k}}
    case LGlue{j} LWhen{t, o}:
      LGlue{KBoth{j, fin(LWhen{t, o})}}
    case LWhen{s, n} LPure{y}:
      LGlue{KBoth{fin(LWhen{s, n}), fin(LPure{y})}}
    case LWhen{s, n} LGlue{k}:
      LGlue{KBoth{fin(LWhen{s, n}), k}}
    case LWhen{s, n} LWhen{t, o}:
      LGlue{KBoth{fin(LWhen{s, n}), fin(LWhen{t, o})}}

def seq(a: Lk, b: Lk) -> Lk:
  match a b:
    case LPure{x} LPure{y}:
      LPure{T.Then{x, y}}
    case LPure{x} LGlue{k}:
      LGlue{KThen{fin(LPure{x}), k}}
    case LPure{x} LWhen{t, o}:
      LGlue{KThen{fin(LPure{x}), fin(LWhen{t, o})}}
    case LGlue{j} LPure{y}:
      LGlue{KThen{j, fin(LPure{y})}}
    case LGlue{j} LGlue{k}:
      LGlue{KThen{j, k}}
    case LGlue{j} LWhen{t, o}:
      LGlue{KThen{j, fin(LWhen{t, o})}}
    case LWhen{s, n} LPure{y}:
      LGlue{KThen{fin(LWhen{s, n}), fin(LPure{y})}}
    case LWhen{s, n} LGlue{k}:
      LGlue{KThen{fin(LWhen{s, n}), k}}
    case LWhen{s, n} LWhen{t, o}:
      LGlue{KThen{fin(LWhen{s, n}), fin(LWhen{t, o})}}

def twice(a: Lk) -> Lk:
  match a:
    case LPure{x}:
      LPure{T.Twice{x}}
    case LGlue{k}:
      LGlue{KTwice{k}}
    case LWhen{+t, x}:
      LWhen{t, KTwG{t, KOpt{x}}}

# If, its test and its two ways linked as code: a loop's step where the
# else is Same (same), a choice where it is not.
def choice(same: Bool, t: K, p: K, q: K) -> Lk:
  match same:
    case True{}:
      LWhen{t, p}
    case False{}:
      LGlue{KIf{t, KBr{p, q}}}

def if1(t: Lk, y: T.Program, z: T.Program, same: Bool) -> Lk:
  match t:
    case LPure{x}:
      LPure{T.If{x, T.Br{y, z}}}
    case LGlue{k}:
      choice(same, k, fin(LPure{y}), fin(LPure{z}))
    case LWhen{s, n}:
      choice(same, fin(LWhen{s, n}), fin(LPure{y}), fin(LPure{z}))

def if2(p: Lk, t: Lk, z: T.Program, same: Bool) -> Lk:
  match p:
    case LPure{y}:
      if1(t, y, z, same)
    case LGlue{k}:
      choice(same, fin(t), k, fin(LPure{z}))
    case LWhen{s, n}:
      choice(same, fin(t), fin(LWhen{s, n}), fin(LPure{z}))

def if3(q: Lk, p: Lk, t: Lk, same: Bool) -> Lk:
  match q:
    case LPure{z}:
      if2(p, t, z, same)
    case LGlue{k}:
      choice(same, fin(t), fin(p), k)
    case LWhen{s, n}:
      choice(same, fin(t), fin(p), fin(LWhen{s, n}))

def is.same(f: S.Form) -> Bool:
  match f:
    case S.Same{}:
      True{}
    case _:
      False{}

def lk(f: S.Form) -> Lk:
  match f:
    case S.Same{}:
      LPure{T.Same{}}
    case S.Drop{}:
      LPure{T.Drop{}}
    case S.Both{p, q}:
      both(lk(p), lk(q))
    case S.Left{}:
      LPure{T.Left{}}
    case S.Right{}:
      LPure{T.Right{}}
    case S.Then{p, q}:
      seq(lk(p), lk(q))
    case S.If{t, p, +q}:
      if3(lk(q), lk(p), lk(t), is.same(q))
    case S.Twice{p}:
      twice(lk(p))
    case S.Call{n}:
      LGlue{KCall{n}}

def link.defs(defs: List<&2, S.Form>) -> List<&2, K>:
  match defs:
    case Nil{}:
      []
    case Con{g, rest}:
      fin(lk(g)) <> link.defs(rest)

# A function of the floor, linked.
type Linked is Data:
  Linked{+defs: List<&2, K>, +body: K}

def link(f: S.F) -> Linked:
  match f:
    case S.F{defs, body}:
      Linked{link.defs(defs), fin(lk(body))}

# r, read after the linked code is done with: keeps it borrowed in kev (as
# T.done does for T.exec).
def done.k(r: S.D, k: K) -> S.D:
  match k:
    case KFlat{co}:
      r
    case KBoth{p, q}:
      r
    case KThen{p, q}:
      r
    case KIf{t, b}:
      r
    case KBr{p, q}:
      r
    case KOpt{p}:
      r
    case KTwice{p}:
      r
    case KTwG{t, o}:
      r
    case KCall{n}:
      r

def done.ks(r: S.D, ks: List<&2, K>) -> S.D:
  match ks:
    case Nil{}:
      r
    case Con{g, rest}:
      r

def go(l: Linked, +d: S.D) -> S.D:
  match l:
    case Linked{+defs, +body}:
      done.ks(done.k(kev(defs, body, d, S.Atom{}), body), defs)

# What a function of the floor answers, its calls kept as calls.
def run(f: S.F, +d: S.D) -> S.D:
  go(link(f), d)
