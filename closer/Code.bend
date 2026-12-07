import Base
import ../Spec.bend as S
import ./Expr.bend as X

# From closer's language (Expr.bend) to the floor (Spec.bend's F): the one
# thing tel-laws runs, and the thing its laws are proved of.
#
# The floor has no variables: a function has one input. So the variables in
# scope travel as one datum, the newest first: (x3, (x2, (x1, 0))). A
# variable is a walk into it (Right as many times as there are newer ones,
# then Left); a Let puts its value in front, and its body runs on that.
#
# A part that cannot end the run (no EAbort and no EApp in it: pure) is
# written to answer its value:
#
#   EVar{id}                 Right .. Right Left
#   EZero                    Drop
#   EPair{a, b}              Both{a, b}
#   ELeft{x}, ERight{x}      Then{x, Left}, Then{x, Right}
#   EIf{c, t, e}             If{c, t, e}
#   ELet{id, x, body}        Then{Both{x, Same}, body}
#   ETwice{t}                Then{Twice{t as a change of the scope}, Left}
#
# where t as a change of the scope puts t's answer in place of the newest
# variable: Both{t, Right}; for an If, the If of its two ways' changes;
# for the newest variable itself, Same. So a loop,
# `ELet{s, init, ETwice^K{EIf{go, step, EVar{s}}}}`, is
# `Twice^K{If{go, Both{step, Right}, Same}}`: the shape tel-laws leaves at
# the first test that fails.
#
# Any other part answers a result: (0, value), or (where, what) once the
# run has ended, where being a pair. `bind` threads it: what comes after
# runs only on a value. A function's body answers a result, and so does
# the program.
#
# closer/CodeProof.bend says what of this is proved.

# A scope: its variables, the newest first.
def walk(n: Nat) -> S.Form:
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

def var(m: Maybe<&2, Nat>) -> S.Form:
  match m:
    case Some{n}:
      walk(n)
    case None{}:
      S.Drop{}

# Is id the newest variable?
def front(scope: List<&2, Nat>, id: Nat) -> Bool:
  match scope:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Nat.is_eq(id, j)

# Can it end the run?
def pure(e: X.E) -> Bool:
  match e:
    case X.EVar{id}:
      True{}
    case X.EZero{}:
      True{}
    case X.EPair{a, b}:
      pure(a) && pure(b)
    case X.ELeft{x}:
      pure(x)
    case X.ERight{x}:
      pure(x)
    case X.EIf{c, t, f}:
      pure(c) && pure(t) && pure(f)
    case X.ELet{id, x, body}:
      pure(x) && pure(body)
    case X.ETwice{t}:
      pure(t)
    case X.EApp{fn, arg}:
      False{}
    case X.EAbort{n, v}:
      False{}
    case X.ECall{arg}:
      False{}

# v, or v as a change of the scope: its answer in place of the newest
# variable.
def wrapu(u: Bool, v: S.Form) -> S.Form:
  match u:
    case False{}:
      v
    case True{}:
      S.Both{v, S.Right{}}

# A pure part: its value (u false), or the change of the scope it is (u
# true).
def val(e: X.E, u: Bool, +scope: List<&2, Nat>) -> S.Form:
  match e u:
    case X.EVar{id} False{}:
      var(depth(scope, id))
    case X.EVar{+id} True{}:
      Bool.pick(S.Form, front(scope, id), S.Same{}, S.Both{var(depth(scope, id)), S.Right{}})
    case X.EZero{} u:
      wrapu(u, S.Drop{})
    case X.EPair{a, b} u:
      wrapu(u, S.Both{val(a, False{}, scope), val(b, False{}, scope)})
    case X.ELeft{x} u:
      wrapu(u, S.Then{val(x, False{}, scope), S.Left{}})
    case X.ERight{x} u:
      wrapu(u, S.Then{val(x, False{}, scope), S.Right{}})
    case X.EIf{c, t, f} False{}:
      S.If{val(c, False{}, scope), val(t, False{}, scope), val(f, False{}, scope)}
    case X.EIf{c, t, f} True{}:
      S.If{val(c, False{}, scope), val(t, True{}, scope), val(f, True{}, scope)}
    case X.ELet{id, x, body} u:
      wrapu(u, S.Then{S.Both{val(x, False{}, scope), S.Same{}}, val(body, False{}, id <> scope)})
    case X.ETwice{t} False{}:
      S.Then{S.Twice{val(t, True{}, scope)}, S.Left{}}
    case X.ETwice{t} True{}:
      S.Twice{val(t, True{}, scope)}
    case X.EApp{fn, arg} u:
      wrapu(u, S.Drop{})
    case X.EAbort{n, v} u:
      wrapu(u, S.Drop{})
    case X.ECall{arg} u:
      wrapu(u, S.Drop{})

# Results
# -------

# A number, as a constant.
def num(n: Nat) -> S.Form:
  match n:
    case 0n:
      S.Drop{}
    case 1n+k:
      S.Both{num(k), S.Drop{}}

# The value f answers, as a result.
def ok(f: S.Form) -> S.Form:
  S.Both{S.Drop{}, f}

# r, a result; where it has not ended the run, k with its value in front of
# the scope.
def bind(r: S.Form, k: S.Form) -> S.Form:
  S.Then{S.Both{r, S.Same{}},
    S.If{S.Then{S.Left{}, S.Left{}}, S.Left{}, S.Then{S.Both{S.Then{S.Left{}, S.Right{}}, S.Right{}}, k}}}

# f, written for a scope, where one more value is in front of it.
def under(f: S.Form) -> S.Form:
  S.Then{S.Right{}, f}

# under, of a result: a pure part's stays the shape ok(v).
def under.r(p: Bool, r: S.Form) -> S.Form:
  match p:
    case False{}:
      under(r)
    case True{}:
      match r:
        case S.Both{z, v}:
          S.Both{z, under(v)}
        case other:
          under(other)

# The same where r is known to be a pure part's result, ok(v): its value
# goes in front with no test.
def bnd(p: Bool, r: S.Form, k: S.Form) -> S.Form:
  match p:
    case False{}:
      bind(r, k)
    case True{}:
      match r:
        case S.Both{z, v}:
          S.Then{S.Both{v, S.Same{}}, k}
        case other:
          bind(other, k)

# Where the newest variable holds a result (inside a doubling that can end
# the run): has it ended; and the scope with the result's value there.
def ended() -> S.Form:
  S.Then{S.Left{}, S.Left{}}

def view() -> S.Form:
  S.Both{S.Then{S.Left{}, S.Right{}}, S.Right{}}

# r, written to answer a result, as a change of such a scope: nothing once
# the run has ended, else r's result in place of the newest variable's.
def tr(r: S.Form) -> S.Form:
  S.Both{S.If{ended(), S.Left{}, S.Then{view(), r}}, S.Right{}}

def wrapr(u: Bool, r: S.Form) -> S.Form:
  match u:
    case False{}:
      r
    case True{}:
      tr(r)

# The newest variable's value made a result, to start a doubling.
def enter() -> S.Form:
  S.Both{S.Both{S.Drop{}, S.Left{}}, S.Right{}}

# A part as a result (u false), or as a change of a scope whose newest
# variable holds a result (u true); p says whether the part is pure.
def res(e: X.E, p: Bool, u: Bool, +scope: List<&2, Nat>) -> S.Form:
  match e p u:
    case X.EVar{+id} True{} True{}:
      Bool.pick(S.Form, front(scope, id), S.Same{}, tr(ok(var(depth(scope, id)))))
    case e True{} False{}:
      ok(val(e, False{}, scope))
    case e True{} True{}:
      tr(ok(val(e, False{}, scope)))
    case X.EPair{+a, +b} False{} u:
      wrapr(u, bnd(pure(a), res(a, pure(a), False{}, scope), bnd(pure(b), under.r(pure(b), res(b, pure(b), False{}, scope)), ok(S.Both{S.Then{S.Right{}, S.Left{}}, S.Left{}}))))
    case X.ELeft{+x} False{} u:
      wrapr(u, bnd(pure(x), res(x, pure(x), False{}, scope), ok(S.Then{S.Left{}, S.Left{}})))
    case X.ERight{+x} False{} u:
      wrapr(u, bnd(pure(x), res(x, pure(x), False{}, scope), ok(S.Then{S.Left{}, S.Right{}})))
    case X.EIf{+c, +t, +f} False{} False{}:
      bnd(pure(c), res(c, pure(c), False{}, scope), S.If{S.Left{}, under(res(t, pure(t), False{}, scope)), under(res(f, pure(f), False{}, scope))})
    case X.EIf{+c, +t, +f} False{} True{}:
      Bool.pick(S.Form, pure(c),
        S.If{S.If{ended(), S.Drop{}, S.Then{view(), val(c, False{}, scope)}},
          S.Both{S.Then{view(), res(t, pure(t), False{}, scope)}, S.Right{}},
          res(f, pure(f), True{}, scope)},
        tr(bnd(pure(c), res(c, pure(c), False{}, scope), S.If{S.Left{}, under(res(t, pure(t), False{}, scope)), under(res(f, pure(f), False{}, scope))})))
    case X.ELet{id, +x, +body} False{} u:
      wrapr(u, bnd(pure(x), res(x, pure(x), False{}, scope), res(body, pure(body), False{}, id <> scope)))
    case X.ETwice{+t} False{} False{}:
      S.Then{enter(), S.Then{S.Twice{res(t, pure(t), True{}, scope)}, S.Left{}}}
    case X.ETwice{+t} False{} True{}:
      S.Twice{res(t, pure(t), True{}, scope)}
    case X.EApp{fn, +arg} False{} u:
      wrapr(u, bnd(pure(arg), res(arg, pure(arg), False{}, scope), S.Then{S.Left{}, S.Call{fn}}))
    case X.EAbort{n, +v} False{} u:
      wrapr(u, bnd(pure(v), res(v, pure(v), False{}, scope), S.Both{num(n), S.Left{}}))
    case other False{} u:
      wrapr(u, ok(S.Drop{}))

# A function's body, or the program's: called on a datum, which is its one
# variable; it answers a result.
def entry(+par: Nat, +body: X.E) -> S.Form:
  S.Then{S.Both{S.Same{}, S.Drop{}}, res(body, pure(body), False{}, [par])}

def defs(fns: List<&2, X.Fn>) -> List<&2, S.Form>:
  match fns:
    case Nil{}:
      []
    case Con{fn, rest}:
      match fn:
        case X.Fn{par, body}:
          entry(par, body) <> defs(rest)

# The program, as a function of the floor: on main's input it answers a
# result.
def floor(p: X.Prog) -> S.F:
  match p:
    case X.Prog{fns, main, sites}:
      S.F{defs(fns), entry(0n, main)}

def forms(f: S.Form) -> Nat:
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

def forms.all(ds: List<&2, S.Form>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, rest}:
      Nat.add(forms(d), forms.all(rest))
