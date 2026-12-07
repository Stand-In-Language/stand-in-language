import Base
import ../Spec.bend as S
import ./Expr.bend as X
import ./tel/Loc.bend as L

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

# An expression, the variables it reads, and whether it may end the run.
type DU is Data:
  DU{+e: X.E, +u: List<&2, Nat>, +a: Bool}

def du.e(d: DU) -> X.E:
  match d:
    case DU{e, u, a}:
      e

def du.u(d: DU) -> List<&2, Nat>:
  match d:
    case DU{e, u, a}:
      u

def du.a(d: DU) -> Bool:
  match d:
    case DU{e, u, a}:
      a

def du.one(~k: X.E -> X.E, d: DU) -> DU:
  match d:
    case DU{e, u, a}:
      DU{k(e), u, a}

def du.pair(a: DU, b: DU) -> DU:
  match a:
    case DU{x, ux, ax}:
      match b:
        case DU{y, uy, ay}:
          DU{X.EPair{x, y}, union(ux, uy), ax || ay}

def du.if(c: DU, t: DU, f: DU) -> DU:
  match c:
    case DU{x, ux, ax}:
      match t:
        case DU{y, uy, ay}:
          match f:
            case DU{z, uz, az}:
              DU{X.EIf{x, y, z}, union(ux, union(uy, uz)), ax || ay || az}

def du.let.if(keep: Bool, +id: Nat, x: DU, body: DU) -> DU:
  match keep:
    case False{}:
      body
    case True{}:
      match x:
        case DU{ex, ux, ax}:
          match body:
            case DU{eb, ub, ab}:
              DU{X.ELet{id, ex, eb}, union(ux, del(ub, id)), ax || ab}

# A Let whose variable its body never reads is its body, unless its value
# may end the run (a check: nothing reads it, and it is why it is there).
def du.let(+id: Nat, +x: DU, +body: DU) -> DU:
  du.let.if(has(du.u(body), id) || du.a(x), id, x, body)

def du.loop(+id: Nat, init: DU, test: DU, step: DU) -> DU:
  match init:
    case DU{i, ui, ai}:
      match test:
        case DU{t, ut, at}:
          match step:
            case DU{s, us, as}:
              DU{X.ELoop{id, i, t, s}, union(ui, del(union(ut, us), id)), ai || at || as}

def du.abort(+o: L.Origin, d: DU) -> DU:
  match d:
    case DU{e, u, a}:
      DU{X.EAbort{o, e}, u, True{}}

# The expression without the Lets nothing reads.
def live(e: X.E) -> DU:
  match e:
    case X.EVar{+id}:
      DU{X.EVar{id}, [id], False{}}
    case X.EZero{}:
      DU{X.EZero{}, [], False{}}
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
    case X.EAbort{o, v}:
      du.abort(o, live(v))

# Where a run can end early: every origin an EAbort names, each once.
def site.in(t: List<&2, L.Origin>, +key: String) -> Bool:
  match t:
    case Nil{}:
      False{}
    case Con{o, rest}:
      String.eq(L.origin.key(o), key) || site.in(rest, key)

def site.add(have: Bool, +t: List<&2, L.Origin>, o: L.Origin) -> List<&2, L.Origin>:
  match have:
    case True{}:
      t
    case False{}:
      List.append(&2, L.Origin, t, [o])

def sites(e: X.E, +t: List<&2, L.Origin>) -> List<&2, L.Origin>:
  match e:
    case X.EPair{a, b}:
      sites(b, sites(a, t))
    case X.ELeft{x}:
      sites(x, t)
    case X.ERight{x}:
      sites(x, t)
    case X.EIf{c, y, n}:
      sites(n, sites(y, sites(c, t)))
    case X.ELet{id, x, body}:
      sites(body, sites(x, t))
    case X.ELoop{id, init, test, step}:
      sites(step, sites(test, sites(init, t)))
    case X.EAbort{+o, v}:
      site.add(site.in(t, L.origin.key(o)), t, o)
    case _:
      t

def site.at(t: List<&2, L.Origin>, +key: String) -> Nat:
  match t:
    case Nil{}:
      0n
    case Con{o, rest}:
      Bool.pick(Nat, String.eq(L.origin.key(o), key), 0n, 1n+site.at(rest, key))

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

# How many newer variables are in scope. A scope holds 1 + id for a
# variable, and 0 for a value with no name.
def depth(scope: List<&2, Nat>, +id: Nat) -> Maybe<&2, Nat>:
  match scope:
    case Nil{}:
      None{}
    case Con{j, rest}:
      depth.at(Nat.is_eq(1n+id, j), depth(rest, id))

def var(m: Maybe<&2, Nat>) -> S.F:
  match m:
    case Some{n}:
      walk(n)
    case None{}:
      S.Drop{}

# A number, as a constant.
def num(n: Nat) -> S.F:
  match n:
    case 0n:
      S.Drop{}
    case 1n+k:
      S.Both{num(k), S.Drop{}}

def one() -> S.F:
  S.Both{S.Drop{}, S.Drop{}}

# A piece of code that cannot end the run answers its value. One that can
# answers a result: (0, value), or (where, what) with where not 0 once the
# run has ended: where is 1 + the number of the origin (sites), what the
# value that failed.
type G is Data:
  G{+pure: Bool, +f: S.F}

def g.pure(g: G) -> Bool:
  match g:
    case G{pure, f}:
      pure

def g.f(g: G) -> S.F:
  match g:
    case G{pure, f}:
      f

# As a result, either way.
def lift(g: G) -> S.F:
  match g:
    case G{pure, f}:
      match pure:
        case True{}:
          S.Both{S.Drop{}, f}
        case False{}:
          f

# r, a result; where it has not ended the run, k with its value in front of
# the scope.
def bind(r: S.F, k: S.F) -> S.F:
  S.Then{S.Both{r, S.Same{}},
    S.If{S.Then{S.Left{}, S.Left{}}, S.Left{}, S.Then{S.Both{S.Then{S.Left{}, S.Right{}}, S.Right{}}, k}}}

# f, written for a scope, where one more value is in front of it.
def under(f: S.F) -> S.F:
  S.Then{S.Right{}, f}

def pair2(a: G, b: G) -> G:
  match a:
    case G{pa, fa}:
      match pa:
        case True{}:
          match b:
            case G{pb, fb}:
              match pb:
                case True{}:
                  G{True{}, S.Both{fa, fb}}
                case False{}:
                  G{False{}, bind(fb, S.Both{S.Drop{}, S.Both{under(fa), S.Left{}}})}
        case False{}:
          G{False{}, bind(fa, bind(under(lift(b)), S.Both{S.Drop{}, S.Both{S.Then{S.Right{}, S.Left{}}, S.Left{}}}))}

def half(side: S.F, x: G) -> G:
  match x:
    case G{pure, f}:
      match pure:
        case True{}:
          G{True{}, seq(f, side)}
        case False{}:
          G{False{}, bind(f, S.Both{S.Drop{}, S.Then{S.Left{}, side}})}

def if3(c: G, +t: G, +e: G) -> G:
  match c:
    case G{pc, fc}:
      match pc:
        case True{}:
          Bool.pick(G, g.pure(t) && g.pure(e), G{True{}, S.If{fc, g.f(t), g.f(e)}}, G{False{}, S.If{fc, lift(t), lift(e)}})
        case False{}:
          G{False{}, bind(fc, S.If{S.Left{}, under(lift(t)), under(lift(e))})}

def let2(x: G, +body: G) -> G:
  match x:
    case G{px, fx}:
      match px:
        case True{}:
          G{g.pure(body), S.Then{S.Both{fx, S.Same{}}, g.f(body)}}
        case False{}:
          G{False{}, bind(fx, lift(body))}

# A loop that may end the run. Its state in front of the scope is a result
# whose value is (go on?, state): (0, (1, x)) while it goes on, (0, (0, x))
# once its test has failed, (where, what) once the run has ended. A round:
# the test, then the step.
def loop.run(test: G, step: G) -> S.F:
  match test:
    case G{pt, ft}:
      match pt:
        case True{}:
          S.If{ft, bind(lift(step), S.Both{S.Drop{}, S.Both{one(), S.Left{}}}), S.Both{S.Drop{}, S.Both{S.Drop{}, S.Left{}}}}
        case False{}:
          bind(ft, S.If{S.Left{},
            under(bind(lift(step), S.Both{S.Drop{}, S.Both{one(), S.Left{}}})),
            under(S.Both{S.Drop{}, S.Both{S.Drop{}, S.Left{}}})})

def loop.ends(test: G, step: G) -> S.F:
  S.Then{S.Both{S.Both{S.Drop{}, S.Both{one(), S.Left{}}}, S.Right{}},
    S.Then{twice(K(),
        S.If{S.If{S.Then{S.Left{}, S.Left{}}, S.Drop{}, S.Then{S.Left{}, S.Then{S.Right{}, S.Left{}}}},
          S.Both{S.Then{S.Both{S.Then{S.Left{}, S.Then{S.Right{}, S.Right{}}}, S.Right{}}, loop.run(test, step)}, S.Right{}},
          S.Same{}}),
      S.Then{S.Left{}, S.If{S.Left{}, S.Same{}, S.Both{S.Drop{}, S.Then{S.Right{}, S.Right{}}}}}}}

def loop3(init: G, +test: G, +step: G) -> G:
  match init:
    case G{pi, fi}:
      match pi:
        case True{}:
          Bool.pick(G, g.pure(test) && g.pure(step),
            G{True{}, S.Then{S.Both{fi, S.Same{}}, S.Then{twice(K(), S.If{g.f(test), S.Both{g.f(step), S.Right{}}, S.Same{}}), S.Left{}}}},
            G{False{}, S.Then{S.Both{fi, S.Same{}}, loop.ends(test, step)}})
        case False{}:
          G{False{}, bind(fi, loop.ends(test, step))}

def abort2(+at: S.F, v: G) -> G:
  match v:
    case G{pv, fv}:
      match pv:
        case True{}:
          G{False{}, S.Both{at, fv}}
        case False{}:
          G{False{}, bind(fv, S.Both{at, S.Left{}})}

# The scope with one more variable in front.
def into(id: Nat, scope: List<&2, Nat>) -> List<&2, Nat>:
  Con{1n+id, scope}

def gen(e: X.E, +scope: List<&2, Nat>, +t: List<&2, L.Origin>) -> G:
  match e:
    case X.EVar{id}:
      G{True{}, var(depth(scope, id))}
    case X.EZero{}:
      G{True{}, S.Drop{}}
    case X.EPair{a, b}:
      pair2(gen(a, scope, t), gen(b, scope, t))
    case X.ELeft{x}:
      half(S.Left{}, gen(x, scope, t))
    case X.ERight{x}:
      half(S.Right{}, gen(x, scope, t))
    case X.EIf{c, y, n}:
      if3(gen(c, scope, t), gen(y, scope, t), gen(n, scope, t))
    case X.ELet{+id, x, body}:
      let2(gen(x, scope, t), gen(body, into(id, scope), t))
    case X.ELoop{+id, init, test, step}:
      loop3(gen(init, scope, t), gen(test, into(id, scope), t), gen(step, into(id, scope), t))
    case X.ECall{arg}:
      G{True{}, S.Drop{}}
    case X.EAbort{o, v}:
      abort2(num(1n+site.at(t, L.origin.key(o))), gen(v, scope, t))

# The program: main's expression over variable 0, its input. Where it has
# checks (traps), what it answers is a result; sites says where each is.
type Prog is Data:
  Prog{+f: S.F, +traps: Bool, +sites: List<&2, L.Origin>}

def prog.of(g: G, sites: List<&2, L.Origin>) -> Prog:
  match g:
    case G{pure, f}:
      Prog{S.Then{S.Both{S.Same{}, S.Drop{}}, f}, Bool.not(pure), sites}

def prog.at(+e: X.E, +t: List<&2, L.Origin>) -> Prog:
  prog.of(gen(e, [1n], t), t)

def prog(e: X.E) -> Prog:
  +l = du.e(live(e))
  prog.at(l, sites(l, []))

def prog.f(p: Prog) -> S.F:
  match p:
    case Prog{f, traps, sites}:
      f

def floor(e: X.E) -> S.F:
  prog.f(prog(e))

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
