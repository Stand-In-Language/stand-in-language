import Base
import ../Spec.bend as S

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
def const(f: S.F) -> Maybe<&2, U32>:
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

def is.row(f: S.F) -> Bool:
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

# A piece of a row, doubled k times: a row inside it takes brackets.
def text(f: S.F, +k: Nat) -> String:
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
      pow(k, False{}, Bool.pick(String, is.some(const(S.Both{p, q})), num.text(const(S.Both{p, q})), "(" ++ text(p, 0n) ++ ", " ++ text(q, 0n) ++ ")"))
    case S.Then{+p, q}:
      pow(k, True{}, wrap(is.row(p), text(p, 0n)) ++ " " ++ text(q, 0n))
    case S.If{t, p, q}:
      pow(k, False{}, "if(" ++ text(t, 0n) ++ ", " ++ text(p, 0n) ++ ", " ++ text(q, 0n) ++ ")")
    case S.Twice{p}:
      text(p, 1n+k)

def floor.text(f: S.F) -> String:
  "main = " ++ text(f, 0n) ++ "\n"
