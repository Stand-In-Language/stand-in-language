import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R
import ./Cat.bend as C
import ./Square.bend as Q

# G is a functor, and more: an embedding of Laws into Core. Each category
# is a preorder, so a functor is a map of objects that keeps the order
# (G.map); G also brings the order back (G.reflect): G(p) is below G(q)
# only where p is below q. Both stand on the square (Square.bend) and on
# the machine being a function of its state: two runs that end, end with
# the same value (det).

# Tells a pair from the rest, and 0 from the rest.
def Is.pair(v: Co.V) -> Type:
  match v:
    case Co.VPair{a, b}:
      Unit
    case _:
      Empty

def Is.zero(v: Co.V) -> Type:
  match v:
    case Co.VZero{}:
      Unit
    case _:
      Empty

def v.left(v: Co.V) -> Co.V:
  match v:
    case Co.VPair{a, b}:
      a
    case _:
      Co.VZero{}

def v.right(v: Co.V) -> Co.V:
  match v:
    case Co.VPair{a, b}:
      b
    case _:
      Co.VZero{}

# Data is in the core as itself: two data that are the same core value are
# the same.
def emb.inj(a: S.D, b: S.D, +e: {C.emb(a) == C.emb(b) : Co.V}) -> {a == b : S.D}:
  match a b:
    case S.Atom{} S.Atom{}:
      {==}
    case S.Atom{} S.Pair{x, y}:
      Empty.absurd({S.Atom{} == S.Pair{x, y} : S.D}, (%e : Is.zero(_); Unit{}))
    case S.Pair{x, y} S.Atom{}:
      Empty.absurd({S.Pair{x, y} == S.Atom{} : S.D}, (%e : Is.pair(_); Unit{}))
    case S.Pair{x, y} S.Pair{u, w}:
      %emb.inj(x, u, Equal.cong(Co.V, Co.V, v => v.left(v), Co.VPair{C.emb(x), C.emb(y)}, Co.VPair{C.emb(u), C.emb(w)}, e)) : {S.Pair{x, y} == S.Pair{_, w} : S.D}
      %emb.inj(y, w, Equal.cong(Co.V, Co.V, v => v.right(v), Co.VPair{C.emb(x), C.emb(y)}, Co.VPair{C.emb(u), C.emb(w)}, e)) : {S.Pair{x, y} == S.Pair{x, _} : S.D}
      {==}

# Tells a run that has ended with a value from the rest.
def Not.done(s: R.St) -> Type:
  match s:
    case R.SDone{v, c}:
      Empty
    case _:
      Unit

def done.v(s: R.St) -> Co.V:
  match s:
    case R.SDone{v, c}:
      v
    case _:
      Co.VZero{}

def same.done(-v: Co.V, -cv: R.Cost, -w: Co.V, -c: R.Cost, -w2: Co.V, -c2: R.Cost,
  h1: {R.SDone{v, cv} == R.SDone{w, c} : R.St}, h2: {R.SDone{v, cv} == R.SDone{w2, c2} : R.St}) -> {w == w2 : Co.V}:
  Equal.trans(Co.V, w, v, w2,
    Equal.sym(Co.V, v, w, Equal.cong(R.St, Co.V, s => done.v(s), R.SDone{v, cv}, R.SDone{w, c}, h1)),
    Equal.cong(R.St, Co.V, s => done.v(s), R.SDone{v, cv}, R.SDone{w2, c2}, h2))

# The machine is a function of its state: from one state, a run of n steps
# and a run of m steps that both end, end with the same value.
def det(n: Nat, s: R.St, m: Nat, -w: Co.V, -c: R.Cost, -w2: Co.V, -c2: R.Cost,
  h1: {R.run.go(n, s) == R.SDone{w, c} : R.St}, h2: {R.run.go(m, s) == R.SDone{w2, c2} : R.St}) -> {w == w2 : Co.V}:
  match n:
    case 0n:
      match s:
        case R.SDone{v, cv}:
          match m:
            case 0n:
              same.done(v, cv, w, c, w2, c2, h1, h2)
            case 1n+j:
              same.done(v, cv, w, c, w2, c2, h1, h2)
        case R.SErr{msg, cv}:
          Empty.absurd({w == w2 : Co.V}, (%h1 : Not.done(_); Unit{}))
        case R.SEval{x, env, ks, cv}:
          Empty.absurd({w == w2 : Co.V}, (%h1 : Not.done(_); Unit{}))
        case R.SRet{v, ks, cv}:
          Empty.absurd({w == w2 : Co.V}, (%h1 : Not.done(_); Unit{}))
    case 1n+f:
      match s:
        case R.SDone{v, cv}:
          match m:
            case 0n:
              same.done(v, cv, w, c, w2, c2, h1, h2)
            case 1n+j:
              same.done(v, cv, w, c, w2, c2, h1, h2)
        case R.SErr{msg, cv}:
          Empty.absurd({w == w2 : Co.V}, (%h1 : Not.done(_); Unit{}))
        case R.SEval{x, env, ks, cv}:
          match m:
            case 0n:
              Empty.absurd({w == w2 : Co.V}, (%h2 : Not.done(_); Unit{}))
            case 1n+j:
              det(f, R.eval(x, env, ks, cv), j, w, c, w2, c2, h1, h2)
        case R.SRet{v, ks, cv}:
          match m:
            case 0n:
              Empty.absurd({w == w2 : Co.V}, (%h2 : Not.done(_); Unit{}))
            case 1n+j:
              det(f, R.ret(v, ks, cv), j, w, c, w2, c2, h1, h2)

# The machine about to run x on d.
def at(x: Co.V, d: S.D) -> R.St:
  R.SEval{x, Some{C.emb(d)}, [], R.cost.none()}

# What G(f) answers on d is what f means on d, and nothing else.
def only(+f: S.F, +d: S.D, -w: Co.V, a: C.Ans(C.g(f), d, w)) -> {w == C.emb(S.mean(f, d)) : Co.V}:
  (n, r) = a
  (c, h) = r
  det(n, at(C.g(f), d), C.fuel(f, d, 1n), w, c, C.emb(S.mean(f, d)), C.cost(f, d, R.cost.none()), h, Q.square(f, d))

# G(f) does answer on d.
def does(+f: S.F, +d: S.D) -> C.Ans(C.g(f), d, C.emb(S.mean(f, d))):
  (C.fuel(f, d, 1n), (C.cost(f, d, R.cost.none()), Q.square(f, d)))

# G keeps the order: where q means what p means, G(q) answers what G(p)
# answers.
def G.map(+p: S.F, +q: S.F, h: C.Le.l(p, q), +d: S.D, -w: Co.V, a: C.Ans(C.g(p), d, w)) -> C.Ans(C.g(q), d, w):
  %Equal.sym(Co.V, w, C.emb(S.mean(p, d)), only(p, d, w, a)) : C.Ans(C.g(q), d, _)
  %Equal.sym(S.D, S.mean(p, d), S.mean(q, d), h(d)) : C.Ans(C.g(q), d, C.emb(_))
  does(q, d)

def reflect.at(+p: S.F, +q: S.F, +d: S.D, a: C.Ans(C.g(q), d, C.emb(S.mean(p, d)))) -> {S.mean(p, d) == S.mean(q, d) : S.D}:
  emb.inj(S.mean(p, d), S.mean(q, d), only(q, d, C.emb(S.mean(p, d)), a))

# G brings the order back: where G(q) answers what G(p) answers, q means
# what p means.
def G.reflect(+p: S.F, +q: S.F, h: C.Le.c(C.g(p), C.g(q)), +d: S.D) -> {S.mean(p, d) == S.mean(q, d) : S.D}:
  reflect.at(p, q, d, h(d, C.emb(S.mean(p, d)), does(p, d)))
