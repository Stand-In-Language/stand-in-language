import Base
import ../Spec.bend as S
import ./Expr.bend as X

# What a program of closer's language (Expr.bend) means, said on its own:
# no floor, no generator. closer/CodeProof.bend proves that the floor
# function Code.bend writes for a program means this.
#
# The variables in scope are a list of names, the newest first, and their
# values a datum the same way round: (x3, (x2, (x1, 0))). A variable not
# in scope is 0.
#
# A part answers a result, a datum: (0, value), or (where, what) once the
# run has ended (where is a pair: an EAbort's number, which is not 0; an
# EAbort numbered 0 ends nothing). What comes after a part runs only on a
# value (and).

def ok(v: S.D) -> S.D:
  S.Pair{S.Atom{}, v}

# r where it has ended the run, else k.
def and(+r: S.D, k: S.D) -> S.D:
  S.pick(S.D, S.left(r), r, k)

def get(scope: List<&2, Nat>, +id: Nat, +d: S.D) -> S.D:
  match scope:
    case Nil{}:
      S.Atom{}
    case Con{j, rest}:
      Bool.pick(S.D, Nat.is_eq(id, j), S.left(d), get(rest, id, S.right(d)))

# A number, as a datum: n pairs deep.
def num(n: Nat) -> S.D:
  match n:
    case 0n:
      S.Atom{}
    case 1n+k:
      S.Pair{num(k), S.Atom{}}

# e, in a program whose functions are fns (the newest first; each calls
# only older ones), with its variables' values d.
#   ETwice{t}    t, and where that has not ended the run, t again with the
#                newest variable bound to what t answered
#   EApp{n, a}   the n-th function's body on a's value, its parameter the
#                only variable; (0, 0) where there is no such function
def sem(+fns: List<&2, X.Fn>, e: X.E, +scope: List<&2, Nat>, +d: S.D) -> S.D:
  match fns e:
    case fns X.EVar{id}:
      ok(get(scope, id, d))
    case fns X.EZero{}:
      ok(S.Atom{})
    case fns X.EPair{a, b}:
      +ra = sem(fns, a, scope, d)
      +rb = sem(fns, b, scope, d)
      and(ra, and(rb, ok(S.Pair{S.right(ra), S.right(rb)})))
    case fns X.ELeft{x}:
      +r = sem(fns, x, scope, d)
      and(r, ok(S.left(S.right(r))))
    case fns X.ERight{x}:
      +r = sem(fns, x, scope, d)
      and(r, ok(S.right(S.right(r))))
    case fns X.EIf{c, t, f}:
      +rc = sem(fns, c, scope, d)
      and(rc, S.pick(S.D, S.right(rc), sem(fns, t, scope, d), sem(fns, f, scope, d)))
    case fns X.ELet{id, x, body}:
      +rx = sem(fns, x, scope, d)
      and(rx, sem(fns, body, id <> scope, S.Pair{S.right(rx), d}))
    case fns X.ETwice{+t}:
      +r1 = sem(fns, t, scope, d)
      and(r1, sem(fns, t, scope, S.Pair{S.right(r1), S.right(d)}))
    case fns X.EAbort{n, v}:
      +rv = sem(fns, v, scope, d)
      and(rv, S.Pair{num(n), S.right(rv)})
    case fns X.ECall{arg}:
      ok(S.Atom{})
    case Nil{} X.EApp{n, arg}:
      and(sem([], arg, scope, d), ok(S.Atom{}))
    case Con{X.Fn{par, body}, rest} X.EApp{0n, arg}:
      +ra = sem(X.Fn{par, body} <> rest, arg, scope, d)
      and(ra, sem(rest, body, [par], S.Pair{S.right(ra), S.Atom{}}))
    case Con{fn, rest} X.EApp{1n+k, arg}:
      +ra = sem(fn <> rest, arg, scope, d)
      and(ra, sem(rest, X.EApp{k, X.EVar{0n}}, [0n], S.Pair{S.right(ra), S.Atom{}}))
# The program on main's input: a result.
def run(p: X.Prog, +d: S.D) -> S.D:
  match p:
    case X.Prog{fns, main, sites}:
      sem(fns, main, [0n], S.Pair{d, S.Atom{}})
