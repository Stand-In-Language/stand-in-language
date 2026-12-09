import Base
import ../Spec.bend as S
import ./tel/Loc.bend as L
import ./tel/Core.bend as Co
import ./tel/Show.bend as Sh

# Data as regular Telomare writes it, and the floor as tel-laws writes it.

# A number: n + 1 is (n, 0).
def of.nat(n: Nat) -> S.D:
  match n:
    case 0n:
      S.Atom{}
    case 1n+k:
      S.Pair{of.nat(k), S.Atom{}}

# A text: the list of its characters' code points.
def of.string(s: String) -> S.D:
  match s:
    case SNil{}:
      S.Atom{}
    case SCon{Chr{c}, rest}:
      S.Pair{of.nat(U32.to_nat(c)), of.string(rest)}

def succ(m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case Some{k}:
      Some{(k + 1 : U32)}
    case None{}:
      None{}

def to.u32(d: S.D) -> Maybe<&2, U32>:
  match d:
    case S.Atom{}:
      Some{0}
    case S.Pair{n, S.Atom{}}:
      succ(to.u32(n))
    case _:
      None{}

def cons(c: Maybe<&2, U32>, rest: Maybe<&2, String>) -> Maybe<&2, String>:
  match c:
    case Some{k}:
      match rest:
        case Some{s}:
          Some{SCon{Chr{k}, s}}
        case None{}:
          None{}
    case None{}:
      None{}

# The text a datum is, if it is a list of numbers.
def to.string(d: S.D) -> Maybe<&2, String>:
  match d:
    case S.Atom{}:
      Some{SNil{}}
    case S.Pair{c, rest}:
      cons(to.u32(c), to.string(rest))

# The floor in tel-laws' own text (impl/GUIDE.md)
# -----------------------------------------------

# The number a constant is, if it is one: 0 is Drop, n + 1 is Both{n, Drop}.
def const(f: S.Form) -> Maybe<&2, U32>:
  match f:
    case S.Drop{}:
      Some{0}
    case S.Both{p, S.Drop{}}:
      succ(const(p))
    case _:
      None{}

def is.some(m: Maybe<&2, U32>) -> Bool:
  match m:
    case Some{k}:
      True{}
    case None{}:
      False{}

def num.text(m: Maybe<&2, U32>) -> String:
  match m:
    case Some{k}:
      U32.show(k)
    case None{}:
      "?"

def is.row(f: S.Form) -> Bool:
  match f:
    case S.Then{p, q}:
      True{}
    case _:
      False{}

def wrap(row: Bool, s: String) -> String:
  match row:
    case True{}:
      "(" ++ s ++ ")"
    case False{}:
      s

# `piece ^ k` where k is not 0.
def pow(k: Nat, row: Bool, s: String) -> String:
  match k:
    case 0n:
      s
    case 1n+j:
      wrap(row, s) ++ " ^ " ++ Nat.show(1n+j)

# A piece of a row, doubled k times: a row inside it takes brackets. A
# call is the name of its definition: base is how many are older than
# the piece's own.
def text(f: S.Form, +k: Nat, +base: Nat) -> String:
  match f:
    case S.Same{}:
      pow(k, False{}, "same")
    case S.Drop{}:
      pow(k, False{}, "0")
    case S.Left{}:
      pow(k, False{}, "left")
    case S.Right{}:
      pow(k, False{}, "right")
    case S.Both{+p, +q}:
      pow(k, False{}, Bool.pick(String, is.some(const(S.Both{p, q})), num.text(const(S.Both{p, q})), "(" ++ text(p, 0n, base) ++ ", " ++ text(q, 0n, base) ++ ")"))
    case S.Then{+p, q}:
      pow(k, True{}, wrap(is.row(p), text(p, 0n, base)) ++ " " ++ text(q, 0n, base))
    case S.If{t, p, q}:
      pow(k, False{}, "if(" ++ text(t, 0n, base) ++ ", " ++ text(p, 0n, base) ++ ", " ++ text(q, 0n, base) ++ ")")
    case S.Twice{p}:
      text(p, 1n+k, base)
    case S.Call{n}:
      pow(k, False{}, "f" ++ Nat.show(Nat.sub(Nat.sub(base, 1n), n)))

# The definitions, the oldest first: count is how many there are from
# this one down.
def defs.text(ds: List<&2, S.Form>, +count: Nat) -> String:
  match ds:
    case Nil{}:
      ""
    case Con{d, rest}:
      defs.text(rest, Nat.sub(count, 1n)) ++ "f" ++ Nat.show(Nat.sub(count, 1n)) ++ " = " ++ text(d, 0n, Nat.sub(count, 1n)) ++ "\n"

# A function of the floor closer wrote, for tel-laws' own command: each
# definition by name, then the program, which answers a result ((0,
# answer), or (where, what) where the run ends early), then main, which
# takes the answer out, or shows "aborted" (the reason needs closer).
# That command writes a name out wherever it is used.
def floor.text(f: S.F) -> String:
  match f:
    case S.F{+defs, body}:
      defs.text(defs, List.length(&2, S.Form, defs))
        ++ "prog = " ++ text(body, 0n, List.length(&2, S.Form, defs)) ++ "\nmain = prog if(left, (\"aborted\", 0), right)\n"

# The end of a run (the bend branch's Session.bend: abort.text, and under
# it check.message, abort.message, value.render; master's describeAbort)
# -----------------------------------------------------------------------

def to.co(d: S.D) -> Co.D:
  match d:
    case S.Atom{}:
      Co.DZero{}
    case S.Pair{a, b}:
      Co.DPair{to.co(a), to.co(b)}

def value.string(+v: S.D, s: Maybe<&2, String>) -> String:
  match s:
    case Some{t}:
      Sh.string(t)
    case None{}:
      Co.show.data(to.co(v))

# A value a check failed on: a number, a text, or as Haskell shows it.
def value.render(+v: S.D, i: Maybe<&2, U32>) -> String:
  match i:
    case Some{n}:
      U32.show(n)
    case None{}:
      value.string(v, to.string(v))

def user.abort(+v: S.D, m: Maybe<&2, String>) -> String:
  match m:
    case Some{t}:
      "user abort: " ++ t
    case None{}:
      "user abort invalid data: " ++ Co.show.data(to.co(v))

def message(k: L.AbortKind, +v: S.D) -> String:
  match k:
    case L.KRefine{}:
      "check failed on " ++ value.render(v, to.u32(v))
    case _:
      user.abort(v, to.string(v))

# What an abort says: what failed, and where it was written.
def abort.text(+o: L.Origin, v: S.D) -> String:
  message(L.Origin.kind(o), v) ++ L.origin.suffix(o)

# How deep a number is.
def count(d: S.D) -> Nat:
  match d:
    case S.Atom{}:
      0n
    case S.Pair{n, z}:
      1n+count(n)

def origin(sites: List<&2, L.Origin>, n: Nat) -> L.Origin:
  match sites:
    case Nil{}:
      L.unknown.origin()
    case Con{o, rest}:
      match n:
        case 0n:
          o
        case 1n+k:
          origin(rest, k)

