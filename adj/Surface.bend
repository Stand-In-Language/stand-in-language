import Base
import ../Spec.bend as S

# G at the surface: a floor function as a program in regular Telomare's
# syntax, for the commands of master and of the bend branch (the oracles)
# and for closer. One definition for each form, the forms it is made of
# above it:
#   Same  \x -> x            Drop   \x -> 0
#   Left  \x -> left x       Right  \x -> right x
#   Both{p, q}   \x -> (p x, q x)
#   Then{p, q}   \x -> q (p x)
#   If{t, p, q}  \x -> if t x then p x else q x
#   Twice{p}     \x -> p (p x)
#   Call{n}      \x -> d x, d the name the n-th definition in sight was
#                given; \x -> 0 where there is none
# A function's definitions are written last one first, since each sees
# only the ones after it.
# Nothing here is proved: what the oracles make of this text is measured
# (adj/test/run.sh).

# The definitions so far, how many, and the number of the last.
type Em is Data:
  Em{+text: String, +next: Nat, +top: Nat}

def fn(n: Nat) -> String:
  "f" ++ Nat.show(n)

def em.text(e: Em) -> String:
  match e:
    case Em{text, next, top}:
      text

def em.next(e: Em) -> Nat:
  match e:
    case Em{text, next, top}:
      next

def em.top(e: Em) -> Nat:
  match e:
    case Em{text, next, top}:
      top

# One more definition, numbered n.
def put(text: String, +n: Nat, body: String) -> Em:
  Em{text ++ fn(n) ++ " = \\x -> " ++ body ++ "\n", 1n+n, n}

# What a call is: the definition's name applied, or 0.
def call(names: List<&2, Nat>, n: Nat) -> String:
  match names n:
    case Nil{} n:
      "0"
    case Con{name, rest} 0n:
      fn(name) ++ " x"
    case Con{name, rest} 1n+k:
      call(rest, k)

# f's definitions, numbered from n on; names are the definitions in sight.
def defs(f: S.Form, +n: Nat, +names: List<&2, Nat>) -> Em:
  match f:
    case S.Same{}:
      put("", n, "x")
    case S.Drop{}:
      put("", n, "0")
    case S.Left{}:
      put("", n, "left x")
    case S.Right{}:
      put("", n, "right x")
    case S.Both{p, q}:
      +ep = defs(p, n, names)
      +eq = defs(q, em.next(ep), names)
      put(em.text(ep) ++ em.text(eq), em.next(eq), "(" ++ fn(em.top(ep)) ++ " x, " ++ fn(em.top(eq)) ++ " x)")
    case S.Then{p, q}:
      +ep = defs(p, n, names)
      +eq = defs(q, em.next(ep), names)
      put(em.text(ep) ++ em.text(eq), em.next(eq), fn(em.top(eq)) ++ " (" ++ fn(em.top(ep)) ++ " x)")
    case S.If{t, p, q}:
      +et = defs(t, n, names)
      +ep = defs(p, em.next(et), names)
      +eq = defs(q, em.next(ep), names)
      put(em.text(et) ++ em.text(ep) ++ em.text(eq), em.next(eq), "if " ++ fn(em.top(et)) ++ " x then " ++ fn(em.top(ep)) ++ " x else " ++ fn(em.top(eq)) ++ " x")
    case S.Twice{p}:
      +ep = defs(p, n, names)
      put(em.text(ep), em.next(ep), fn(em.top(ep)) ++ " (" ++ fn(em.top(ep)) ++ " x)")
    case S.Call{k}:
      put("", n, call(names, k))

# A datum, written.
def lit(d: S.D) -> String:
  match d:
    case S.Atom{}:
      "0"
    case S.Pair{a, b}:
      "(" ++ lit(a) ++ ", " ++ lit(b) ++ ")"

# 1 where the datum at `at` is d, else 0: a test as big as d, with no
# recursion in it.
def same.as(d: S.D, +at: String) -> String:
  match d:
    case S.Atom{}:
      "(if " ++ at ++ " then 0 else 1)"
    case S.Pair{a, b}:
      "(if " ++ at ++ " then (if " ++ same.as(a, "(left " ++ at ++ ")") ++ " then " ++ same.as(b, "(right " ++ at ++ ")") ++ " else 0) else 0)"

# The program that shows 1 where f, on d, answers `want`, and 0 where it
# does not; it ends after its first answer.
def case.of(e: Em, d: S.D, want: S.D) -> String:
  match e:
    case Em{text, next, top}:
      text ++ "main = \\input -> (\\r -> (if " ++ same.as(want, "r") ++ " then \"1\" else \"0\", 0)) (" ++ fn(top) ++ " " ++ lit(d) ++ ")\n"

# A function's definitions, last one first: the text, the next number,
# and the name each was given (first definition first).
type Bk is Data:
  Bk{+text: String, +next: Nat, +names: List<&2, Nat>}

def bk.add(b: Bk, +h: S.Form) -> Bk:
  match b:
    case Bk{text, +next, +names}:
      +e = defs(h, next, names)
      Bk{text ++ em.text(e), em.next(e), em.top(e) <> names}

def all(ds: List<&2, S.Form>, +n: Nat) -> Bk:
  match ds:
    case Nil{}:
      Bk{"", n, []}
    case Con{+h, rest}:
      bk.add(all(rest, n), h)

def whole(b: Bk, +body: S.Form) -> Em:
  match b:
    case Bk{text, +next, +names}:
      +e = defs(body, next, names)
      Em{text ++ em.text(e), em.next(e), em.top(e)}

def book(f: S.F) -> Em:
  match f:
    case S.F{ds, +body}:
      whole(all(ds, 0n), body)

# G at the surface, at one datum: the floor says what it is to answer.
def program(+f: S.F, +d: S.D) -> String:
  case.of(book(f), d, S.mean(f, d))
