import Base
import ../Spec.bend as S
import ./Expr.bend as X

# From closer's expression (Expr.bend) to the floor (Spec.bend's F): the
# one thing tel-laws runs, and the thing its laws are proved of.
#
# The floor has no variables: a function has one input. So the variables in
# scope travel as one datum, the newest first: (x3, (x2, (x1, 0))). A
# variable is a walk into it (Right as many times as there are newer ones,
# then Left); a Let puts its value in front, and its body runs on that.
#
#   EVar{id}                 Right .. Right Left
#   EZero                    Drop
#   EPair{a, b}              Both{a, b}
#   ELeft{x}, ERight{x}      Then{x, Left}, Then{x, Right}
#   EIf{c, t, e}             If{c, t, e}
#   ELet{id, x, body}        Then{Both{x, Same}, body}
#   ELoop{id, init, test, step}
#                            Then{Both{init, Same},
#                              Then{Twice^K{If{test, Both{step, Right}, Same}}, Left}}
#
# The loop is the shape tel-laws leaves at the first test that fails
# (impl/GUIDE.md, section 9), so K rounds of doubling cost what the rounds
# really run. K is 32: a loop of more than 2^32 rounds stops there, with
# the state it has (README: what closer does not keep).

# Sets of variables: lists in rising order, each once.
def has(s: List<&2, Nat>, +x: Nat) -> Bool:
  match s:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Nat.is_eq(x, y) || has(rest, x)

def put.at(c: Cmp, +x: Nat, +y: Nat, +rest: List<&2, Nat>, later: List<&2, Nat>) -> List<&2, Nat>:
  match c:
    case LT{}:
      x <> y <> rest
    case EQ{}:
      y <> rest
    case GT{}:
      y <> later

def put(s: List<&2, Nat>, +x: Nat) -> List<&2, Nat>:
  match s:
    case Nil{}:
      [x]
    case Con{+y, +rest}:
      put.at(Nat.cmp(x, y), x, y, rest, put(rest, x))

def union(a: List<&2, Nat>, b: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Nil{}:
      b
    case Con{x, rest}:
      put(union(rest, b), x)

def del.at(same: Bool, y: Nat, rest: List<&2, Nat>, later: List<&2, Nat>) -> List<&2, Nat>:
  match same:
    case True{}:
      rest
    case False{}:
      y <> later

def del(s: List<&2, Nat>, +x: Nat) -> List<&2, Nat>:
  match s:
    case Nil{}:
      []
    case Con{+y, +rest}:
      del.at(Nat.is_eq(x, y), y, rest, del(rest, x))

# An expression and the variables it reads.
type DU is Data:
  DU{+e: X.E, +u: List<&2, Nat>}

def du.e(d: DU) -> X.E:
  match d:
    case DU{e, u}:
      e

def du.u(d: DU) -> List<&2, Nat>:
  match d:
    case DU{e, u}:
      u

def du.one(~k: X.E -> X.E, d: DU) -> DU:
  match d:
    case DU{e, u}:
      DU{k(e), u}

def du.pair(a: DU, b: DU) -> DU:
  match a:
    case DU{x, ux}:
      match b:
        case DU{y, uy}:
          DU{X.EPair{x, y}, union(ux, uy)}

def du.if(c: DU, t: DU, f: DU) -> DU:
  match c:
    case DU{x, ux}:
      match t:
        case DU{y, uy}:
          match f:
            case DU{z, uz}:
              DU{X.EIf{x, y, z}, union(ux, union(uy, uz))}

def du.let.if(used: Bool, +id: Nat, x: DU, body: DU) -> DU:
  match used:
    case False{}:
      body
    case True{}:
      match x:
        case DU{ex, ux}:
          match body:
            case DU{eb, ub}:
              DU{X.ELet{id, ex, eb}, union(ux, del(ub, id))}

# A Let whose variable its body never reads is its body.
def du.let(+id: Nat, x: DU, +body: DU) -> DU:
  du.let.if(has(du.u(body), id), id, x, body)

def du.loop(+id: Nat, init: DU, test: DU, step: DU) -> DU:
  match init:
    case DU{i, ui}:
      match test:
        case DU{t, ut}:
          match step:
            case DU{s, us}:
              DU{X.ELoop{id, i, t, s}, union(ui, del(union(ut, us), id))}

# The expression without the Lets nothing reads.
def live(e: X.E) -> DU:
  match e:
    case X.EVar{+id}:
      DU{X.EVar{id}, [id]}
    case X.EZero{}:
      DU{X.EZero{}, []}
    case X.EPair{a, b}:
      du.pair(live(a), live(b))
    case X.ELeft{x}:
      du.one(~(y => X.ELeft{y}), live(x))
    case X.ERight{x}:
      du.one(~(y => X.ERight{y}), live(x))
    case X.EIf{c, t, f}:
      du.if(live(c), live(t), live(f))
    case X.ELet{id, x, body}:
      du.let(id, live(x), live(body))
    case X.ELoop{id, init, test, step}:
      du.loop(id, live(init), live(test), live(step))
    case X.ECall{arg}:
      du.one(~(y => X.ECall{y}), live(arg))

# The floor
# ---------

# How many times a loop doubles.
def K() -> Nat:
  32n

def twice(n: Nat, f: S.F) -> S.F:
  match n:
    case 0n:
      f
    case 1n+k:
      S.Twice{twice(k, f)}

# b after a, nested to the right (as tel-laws' own reader nests a row).
def seq(a: S.F, b: S.F) -> S.F:
  match a:
    case S.Then{p, q}:
      S.Then{p, seq(q, b)}
    case S.Same{}:
      b
    case other:
      S.Then{other, b}

def walk(n: Nat) -> S.F:
  match n:
    case 0n:
      S.Left{}
    case 1n+k:
      S.Then{S.Right{}, walk(k)}

def depth.at(same: Bool, later: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match same:
    case True{}:
      Some{0n}
    case False{}:
      match later:
        case Some{n}:
          Some{1n+n}
        case None{}:
          None{}

# How many newer variables are in scope.
def depth(scope: List<&2, Nat>, +id: Nat) -> Maybe<&2, Nat>:
  match scope:
    case Nil{}:
      None{}
    case Con{j, rest}:
      depth.at(Nat.is_eq(id, j), depth(rest, id))

def var(m: Maybe<&2, Nat>) -> S.F:
  match m:
    case Some{n}:
      walk(n)
    case None{}:
      S.Drop{}

def code(e: X.E, +scope: List<&2, Nat>) -> S.F:
  match e:
    case X.EVar{id}:
      var(depth(scope, id))
    case X.EZero{}:
      S.Drop{}
    case X.EPair{a, b}:
      S.Both{code(a, scope), code(b, scope)}
    case X.ELeft{x}:
      seq(code(x, scope), S.Left{})
    case X.ERight{x}:
      seq(code(x, scope), S.Right{})
    case X.EIf{c, t, f}:
      S.If{code(c, scope), code(t, scope), code(f, scope)}
    case X.ELet{+id, x, body}:
      S.Then{S.Both{code(x, scope), S.Same{}}, code(body, id <> scope)}
    case X.ELoop{+id, init, test, step}:
      S.Then{S.Both{code(init, scope), S.Same{}},
        S.Then{twice(K(), S.If{code(test, id <> scope), S.Both{code(step, id <> scope), S.Right{}}, S.Same{}}),
          S.Left{}}}
    case X.ECall{arg}:
      S.Drop{}

# The program: main's expression over variable 0, its input.
def floor(e: X.E) -> S.F:
  S.Then{S.Both{S.Same{}, S.Drop{}}, code(du.e(live(e)), [0n])}

def forms(f: S.F) -> Nat:
  match f:
    case S.Both{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case S.Then{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case S.If{t, p, q}:
      1n+Nat.add(forms(t), Nat.add(forms(p), forms(q)))
    case S.Twice{p}:
      1n+forms(p)
    case _:
      1n
