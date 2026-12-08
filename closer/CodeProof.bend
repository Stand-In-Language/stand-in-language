import Base
import ../Spec.bend as S
import ./Expr.bend as X
import ./Code.bend as Cd
import ./Sem.bend as Sm

# Code.bend is right: the floor function it writes for a program of
# closer's language means what Sem.bend says the program means.
#
#   code_run   S.mean(Cd.floor(p), d) == Sm.run(p, d), for every program p
#              and every input d
#
# No hypothesis on p: variables not in scope, calls of functions that are
# not there, aborts numbered 0 are all in. The steps:
#
#   get.ok     a variable's walk reads the variable
#   chg        a pure part written as a change of the scope puts its value
#              in place of the newest variable
#   pv         a pure part's value, as a result, is what the part means
#   sem.pair   what a part means is a pair (a result)
#   main       a part written as a result means what Sem.bend says, and
#              written as a change of a scope that holds a result, changes
#              it as Sem.bend says; by induction on the functions and the
#              part, as Sem.bend is defined
#
# What is not here: Comp.bend, which reads regular Telomare's term into
# this language, is tested, not proved (closer/README.md).

# Words
# -----

def Is.pair(v: S.D) -> Type:
  match v:
    case S.Pair{a, b}:
      Unit
    case S.Atom{}:
      Empty

# a == b, where p; nothing said where not.
def Pv(p: Bool, a: S.D, b: S.D) -> Type:
  match p:
    case True{}:
      {a == b : S.D}
    case False{}:
      Unit

# Data
# ----

def pick.out(c: S.D, -a: S.D, -b: S.D, -y: S.D) -> {S.pick(S.D, c, S.Pair{a, y}, S.Pair{b, y}) == S.Pair{S.pick(S.D, c, a, b), y} : S.D}:
  match c:
    case S.Atom{}:
      {==}
    case S.Pair{l, r}:
      {==}

def pick.ok(c: S.D, -a: S.D, -b: S.D) -> {S.pick(S.D, c, Sm.ok(a), Sm.ok(b)) == Sm.ok(S.pick(S.D, c, a, b)) : S.D}:
  match c:
    case S.Atom{}:
      {==}
    case S.Pair{l, r}:
      {==}

def pick.pair(c: S.D, -a: S.D, -b: S.D, ha: Is.pair(a), hb: Is.pair(b)) -> Is.pair(S.pick(S.D, c, a, b)):
  match c:
    case S.Atom{}:
      hb
    case S.Pair{l, r}:
      ha

def and.pair(r: S.D, -k: S.D, hr: Is.pair(r), hk: Is.pair(k)) -> Is.pair(Sm.and(r, k)):
  match r:
    case S.Atom{}:
      hk
    case S.Pair{w, v}:
      match w:
        case S.Atom{}:
          hk
        case S.Pair{l, m}:
          Unit{}

# A result the newest variable holds, left as it is, is the result of
# reading it.
def held(z: S.D, hz: Is.pair(z)) -> {z == Sm.and(z, Sm.ok(S.right(z))) : S.D}:
  match z:
    case S.Atom{}:
      Empty.absurd({S.Atom{} == Sm.and(S.Atom{}, Sm.ok(S.right(S.Atom{}))) : S.D}, hz)
    case S.Pair{w, v}:
      match w:
        case S.Atom{}:
          {==}
        case S.Pair{l, m}:
          {==}

# Variables and numbers
# ---------------------

def at.ok(ds: List<&2, S.Form>, b: Bool, m: Maybe<&2, Nat>, -d: S.D, -g: S.D, h: {S.form(ds, Cd.var(m), S.right(d)) == g : S.D})
  -> {S.form(ds, Cd.var(Cd.depth.at(b, m)), d) == Bool.pick(S.D, b, S.left(d), g) : S.D}:
  match ds b m:
    case Nil{} True{} m:
      {==}
    case Nil{} False{} Some{n}:
      h
    case Nil{} False{} None{}:
      h
    case Con{f, r} True{} m:
      {==}
    case Con{f, r} False{} Some{n}:
      h
    case Con{f, r} False{} None{}:
      h

# A variable's walk reads the variable.
def get.ok(+ds: List<&2, S.Form>, scope: List<&2, Nat>, +id: Nat, +d: S.D) -> {S.form(ds, Cd.var(Cd.depth(scope, id)), d) == Sm.get(scope, id, d) : S.D}:
  match ds scope:
    case Nil{} Nil{}:
      {==}
    case Con{f, r} Nil{}:
      {==}
    case ds Con{+j, +rest}:
      at.ok(ds, Nat.is_eq(id, j), Cd.depth(rest, id), d, Sm.get(rest, id, S.right(d)), get.ok(ds, rest, id, S.right(d)))

def num.ok(+ds: List<&2, S.Form>, n: Nat, -q: S.D) -> {S.form(ds, Cd.num(n), q) == Sm.num(n) : S.D}:
  match ds n:
    case Nil{} 0n:
      {==}
    case Con{f, r} 0n:
      {==}
    case Nil{} 1n+k:
      Equal.cong(S.D, S.D, v => S.Pair{v, S.Atom{}}, S.form([], Cd.num(k), q), Sm.num(k), num.ok([], k, q))
    case Con{f, r} 1n+k:
      Equal.cong(S.D, S.D, v => S.Pair{v, S.Atom{}}, S.form(f <> r, Cd.num(k), q), Sm.num(k), num.ok(f <> r, k, q))

# The generator's pieces
# ----------------------

# A part said to be pure is written as its value, made a result.
def res.pure(e: X.E, -count: Nat, -scope: List<&2, Nat>) -> {Cd.res(e, True{}, False{}, count, scope) == Cd.ok(Cd.val(e, False{}, scope)) : S.Form}:
  match e:
    case X.EVar{id}:
      {==}
    case X.EZero{}:
      {==}
    case X.EPair{a, b}:
      {==}
    case X.ELeft{x}:
      {==}
    case X.ERight{x}:
      {==}
    case X.EIf{c, t, f}:
      {==}
    case X.ELet{id, x, body}:
      {==}
    case X.ETwice{t}:
      {==}
    case X.EApp{fn, arg}:
      {==}
    case X.EAbort{n, v}:
      {==}
    case X.ECall{arg}:
      {==}

# bnd: the part's result where it has ended the run, else what comes after
# with its value in front of the scope.
def bnd.ok(ds: List<&2, S.Form>, p: Bool, +e: X.E, -count: Nat, -scope: List<&2, Nat>, -k: S.Form, -q: S.D)
  -> {S.form(ds, Cd.bnd(p, Cd.res(e, p, False{}, count, scope), k), q)
      == Sm.and(S.form(ds, Cd.res(e, p, False{}, count, scope), q), S.form(ds, k, S.Pair{S.right(S.form(ds, Cd.res(e, p, False{}, count, scope), q)), q})) : S.D}:
  match ds p:
    case Nil{} True{}:
      %Equal.sym(S.Form, Cd.res(e, True{}, False{}, count, scope), Cd.ok(Cd.val(e, False{}, scope)), res.pure(e, count, scope)) : {S.form([], Cd.bnd(True{}, _, k), q) == Sm.and(S.form([], _, q), S.form([], k, S.Pair{S.right(S.form([], _, q)), q})) : S.D}
      {==}
    case Nil{} False{}:
      {==}
    case Con{f, r} True{}:
      %Equal.sym(S.Form, Cd.res(e, True{}, False{}, count, scope), Cd.ok(Cd.val(e, False{}, scope)), res.pure(e, count, scope)) : {S.form(f <> r, Cd.bnd(True{}, _, k), q) == Sm.and(S.form(f <> r, _, q), S.form(f <> r, k, S.Pair{S.right(S.form(f <> r, _, q)), q})) : S.D}
      {==}
    case Con{f, r} False{}:
      {==}

# The same for a part written under one more value (a pair's second).
def bnd.under(ds: List<&2, S.Form>, p: Bool, +e: X.E, -count: Nat, -scope: List<&2, Nat>, -k: S.Form, -w: S.D, -q: S.D)
  -> {S.form(ds, Cd.bnd(p, Cd.under.r(p, Cd.res(e, p, False{}, count, scope)), k), S.Pair{w, q})
      == Sm.and(S.form(ds, Cd.res(e, p, False{}, count, scope), q), S.form(ds, k, S.Pair{S.right(S.form(ds, Cd.res(e, p, False{}, count, scope), q)), S.Pair{w, q}})) : S.D}:
  match ds p:
    case Nil{} True{}:
      %Equal.sym(S.Form, Cd.res(e, True{}, False{}, count, scope), Cd.ok(Cd.val(e, False{}, scope)), res.pure(e, count, scope)) : {S.form([], Cd.bnd(True{}, Cd.under.r(True{}, _), k), S.Pair{w, q}) == Sm.and(S.form([], _, q), S.form([], k, S.Pair{S.right(S.form([], _, q)), S.Pair{w, q}})) : S.D}
      {==}
    case Nil{} False{}:
      {==}
    case Con{f, r} True{}:
      %Equal.sym(S.Form, Cd.res(e, True{}, False{}, count, scope), Cd.ok(Cd.val(e, False{}, scope)), res.pure(e, count, scope)) : {S.form(f <> r, Cd.bnd(True{}, Cd.under.r(True{}, _), k), S.Pair{w, q}) == Sm.and(S.form(f <> r, _, q), S.form(f <> r, k, S.Pair{S.right(S.form(f <> r, _, q)), S.Pair{w, q}})) : S.D}
      {==}
    case Con{f, r} False{}:
      {==}

# Where a part is looked at: the scope's newest value, or (where the
# newest variable holds a result) that result's value.
def pt(u: Bool, z: S.D) -> S.D:
  match u:
    case False{}:
      z
    case True{}:
      S.right(z)

# What is said of a part's code, run on (z, y), s being what the part
# means at (pt(u, z), y): it answers s; or, as a change of a scope that
# holds a result, leaves a run that has ended as it is and else puts s
# there.
def Goal(u: Bool, lhs: S.D, z: S.D, y: S.D, s: S.D) -> Type:
  match u:
    case False{}:
      {lhs == s : S.D}
    case True{}:
      {lhs == S.Pair{Sm.and(z, s), y} : S.D}

def Hz(u: Bool, z: S.D) -> Type:
  match u:
    case False{}:
      Unit
    case True{}:
      Is.pair(z)

# wrapr: code that answers a result, as it is or as a change.
def wrap.ok(ds: List<&2, S.Form>, u: Bool, -body: S.Form, -z: S.D, -y: S.D, -s: S.D, core: {S.form(ds, body, S.Pair{pt(u, z), y}) == s : S.D})
  -> Goal(u, S.form(ds, Cd.wrapr(u, body), S.Pair{z, y}), z, y, s):
  match ds u:
    case Nil{} False{}:
      core
    case Nil{} True{}:
      %Equal.sym(S.D, S.form([], body, S.Pair{S.right(z), y}), s, core) : {S.Pair{S.pick(S.D, S.left(z), z, _), y} == S.Pair{Sm.and(z, s), y} : S.D}
      {==}
    case Con{f, r} False{}:
      core
    case Con{f, r} True{}:
      %Equal.sym(S.D, S.form(f <> r, body, S.Pair{S.right(z), y}), s, core) : {S.Pair{S.pick(S.D, S.left(z), z, _), y} == S.Pair{Sm.and(z, s), y} : S.D}
      {==}

# Pure parts
# ----------

def var.chg2(ds: List<&2, S.Form>, b: Bool, -m: Maybe<&2, Nat>, -x: S.D, -y: S.D)
  -> {S.form(ds, Bool.pick(S.Form, b, S.Same{}, S.Both{Cd.var(Cd.depth.at(b, m)), S.Right{}}), S.Pair{x, y}) == S.Pair{S.form(ds, Cd.var(Cd.depth.at(b, m)), S.Pair{x, y}), y} : S.D}:
  match ds b:
    case Nil{} True{}:
      {==}
    case Nil{} False{}:
      {==}
    case Con{f, r} True{}:
      {==}
    case Con{f, r} False{}:
      {==}

def var.chg(+ds: List<&2, S.Form>, scope: List<&2, Nat>, +id: Nat, -x: S.D, -y: S.D)
  -> {S.form(ds, Bool.pick(S.Form, Cd.front(scope, id), S.Same{}, S.Both{Cd.var(Cd.depth(scope, id)), S.Right{}}), S.Pair{x, y}) == S.Pair{S.form(ds, Cd.var(Cd.depth(scope, id)), S.Pair{x, y}), y} : S.D}:
  match ds scope:
    case Nil{} Nil{}:
      {==}
    case Con{f, r} Nil{}:
      {==}
    case ds Con{+j, +rest}:
      var.chg2(ds, Nat.is_eq(id, j), Cd.depth(rest, id), x, y)

# A pure part written as a change of the scope puts its value in place of
# the newest variable.
def chg(+fns: List<&2, X.Fn>, e: X.E, +scope: List<&2, Nat>, +x: S.D, +y: S.D)
  -> {S.form(Cd.defs(fns), Cd.val(e, True{}, scope), S.Pair{x, y}) == S.Pair{S.form(Cd.defs(fns), Cd.val(e, False{}, scope), S.Pair{x, y}), y} : S.D}:
  match fns e:
    case fns X.EVar{+id}:
      var.chg(Cd.defs(fns), scope, id, x, y)
    case fns X.EZero{}:
      {==}
    case fns X.EPair{a, b}:
      {==}
    case fns X.ELeft{a}:
      {==}
    case fns X.ERight{a}:
      {==}
    case fns X.EIf{+c, +t, +f}:
      %Equal.sym(S.D, S.form(Cd.defs(fns), Cd.val(t, True{}, scope), S.Pair{x, y}), S.Pair{S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y}, chg(fns, t, scope, x, y))
        : {S.pick(S.D, S.form(Cd.defs(fns), Cd.val(c, False{}, scope), S.Pair{x, y}), _, S.form(Cd.defs(fns), Cd.val(f, True{}, scope), S.Pair{x, y})) == S.Pair{S.pick(S.D, S.form(Cd.defs(fns), Cd.val(c, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(f, False{}, scope), S.Pair{x, y})), y} : S.D}
      %Equal.sym(S.D, S.form(Cd.defs(fns), Cd.val(f, True{}, scope), S.Pair{x, y}), S.Pair{S.form(Cd.defs(fns), Cd.val(f, False{}, scope), S.Pair{x, y}), y}, chg(fns, f, scope, x, y))
        : {S.pick(S.D, S.form(Cd.defs(fns), Cd.val(c, False{}, scope), S.Pair{x, y}), S.Pair{S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y}, _) == S.Pair{S.pick(S.D, S.form(Cd.defs(fns), Cd.val(c, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(f, False{}, scope), S.Pair{x, y})), y} : S.D}
      pick.out(S.form(Cd.defs(fns), Cd.val(c, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(f, False{}, scope), S.Pair{x, y}), y)
    case fns X.ELet{id, a, body}:
      {==}
    case fns X.ETwice{+t}:
      %Equal.sym(S.D, S.form(Cd.defs(fns), Cd.val(t, True{}, scope), S.Pair{x, y}), S.Pair{S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y}, chg(fns, t, scope, x, y))
        : {S.form(Cd.defs(fns), Cd.val(t, True{}, scope), _) == S.Pair{S.left(S.form(Cd.defs(fns), Cd.val(t, True{}, scope), _)), y} : S.D}
      %Equal.sym(S.D, S.form(Cd.defs(fns), Cd.val(t, True{}, scope), S.Pair{S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y}), S.Pair{S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y}), y}, chg(fns, t, scope, S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y))
        : {_ == S.Pair{S.left(_), y} : S.D}
      {==}
    case Nil{} X.EApp{n, arg}:
      {==}
    case Con{fn, rest} X.EApp{n, arg}:
      {==}
    case fns X.EAbort{n, v}:
      {==}
    case fns X.ECall{arg}:
      {==}

# A doubled pure part, as a value: the part on the scope with its own
# answer for the newest variable.
def tw.val(+fns: List<&2, X.Fn>, +t: X.E, +scope: List<&2, Nat>, +x: S.D, +y: S.D)
  -> {S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y}) == S.form(Cd.defs(fns), S.Then{S.Twice{Cd.val(t, True{}, scope)}, S.Left{}}, S.Pair{x, y}) : S.D}:
  match fns:
    case Nil{}:
      %Equal.sym(S.D, S.form(Cd.defs([]), Cd.val(t, True{}, scope), S.Pair{x, y}), S.Pair{S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{x, y}), y}, chg([], t, scope, x, y))
        : {S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{x, y}), y}) == S.left(S.form(Cd.defs([]), Cd.val(t, True{}, scope), _)) : S.D}
      %Equal.sym(S.D, S.form(Cd.defs([]), Cd.val(t, True{}, scope), S.Pair{S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{x, y}), y}), S.Pair{S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{x, y}), y}), y}, chg([], t, scope, S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{x, y}), y))
        : {S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs([]), Cd.val(t, False{}, scope), S.Pair{x, y}), y}) == S.left(_) : S.D}
      {==}
    case Con{+fn, +rest}:
      %Equal.sym(S.D, S.form(Cd.defs(fn <> rest), Cd.val(t, True{}, scope), S.Pair{x, y}), S.Pair{S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{x, y}), y}, chg(fn <> rest, t, scope, x, y))
        : {S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{x, y}), y}) == S.left(S.form(Cd.defs(fn <> rest), Cd.val(t, True{}, scope), _)) : S.D}
      %Equal.sym(S.D, S.form(Cd.defs(fn <> rest), Cd.val(t, True{}, scope), S.Pair{S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{x, y}), y}), S.Pair{S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{x, y}), y}), y}, chg(fn <> rest, t, scope, S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{x, y}), y))
        : {S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs(fn <> rest), Cd.val(t, False{}, scope), S.Pair{x, y}), y}) == S.left(_) : S.D}
      {==}

def pair.pv(pa: Bool, pb: Bool, +ra: S.D, +rb: S.D, +va: S.D, +vb: S.D, ha: Pv(pa, ra, Sm.ok(va)), hb: Pv(pb, rb, Sm.ok(vb)))
  -> Pv(pa && pb, Sm.and(ra, Sm.and(rb, Sm.ok(S.Pair{S.right(ra), S.right(rb)}))), Sm.ok(S.Pair{va, vb})):
  match pa pb:
    case True{} True{}:
      %Equal.sym(S.D, ra, Sm.ok(va), ha) : {Sm.and(_, Sm.and(rb, Sm.ok(S.Pair{S.right(_), S.right(rb)}))) == Sm.ok(S.Pair{va, vb}) : S.D}
      %Equal.sym(S.D, rb, Sm.ok(vb), hb) : {Sm.and(Sm.ok(va), Sm.and(_, Sm.ok(S.Pair{va, S.right(_)}))) == Sm.ok(S.Pair{va, vb}) : S.D}
      {==}
    case True{} False{}:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      Unit{}

def left.pv(p: Bool, +r: S.D, +v: S.D, h: Pv(p, r, Sm.ok(v))) -> Pv(p, Sm.and(r, Sm.ok(S.left(S.right(r)))), Sm.ok(S.left(v))):
  match p:
    case True{}:
      %Equal.sym(S.D, r, Sm.ok(v), h) : {Sm.and(_, Sm.ok(S.left(S.right(_)))) == Sm.ok(S.left(v)) : S.D}
      {==}
    case False{}:
      Unit{}

def right.pv(p: Bool, +r: S.D, +v: S.D, h: Pv(p, r, Sm.ok(v))) -> Pv(p, Sm.and(r, Sm.ok(S.right(S.right(r)))), Sm.ok(S.right(v))):
  match p:
    case True{}:
      %Equal.sym(S.D, r, Sm.ok(v), h) : {Sm.and(_, Sm.ok(S.right(S.right(_)))) == Sm.ok(S.right(v)) : S.D}
      {==}
    case False{}:
      Unit{}

def if.pv(pc: Bool, pt: Bool, pf: Bool, +rc: S.D, +rt: S.D, +rf: S.D, +vc: S.D, +vt: S.D, +vf: S.D,
  hc: Pv(pc, rc, Sm.ok(vc)), ht: Pv(pt, rt, Sm.ok(vt)), hf: Pv(pf, rf, Sm.ok(vf)))
  -> Pv(pc && (pt && pf), Sm.and(rc, S.pick(S.D, S.right(rc), rt, rf)), Sm.ok(S.pick(S.D, vc, vt, vf))):
  match pc pt pf:
    case True{} True{} True{}:
      %Equal.sym(S.D, rc, Sm.ok(vc), hc) : {Sm.and(_, S.pick(S.D, S.right(_), rt, rf)) == Sm.ok(S.pick(S.D, vc, vt, vf)) : S.D}
      %Equal.sym(S.D, rt, Sm.ok(vt), ht) : {S.pick(S.D, vc, _, rf) == Sm.ok(S.pick(S.D, vc, vt, vf)) : S.D}
      %Equal.sym(S.D, rf, Sm.ok(vf), hf) : {S.pick(S.D, vc, Sm.ok(vt), _) == Sm.ok(S.pick(S.D, vc, vt, vf)) : S.D}
      pick.ok(vc, vt, vf)
    case True{} True{} False{}:
      Unit{}
    case True{} False{} True{}:
      Unit{}
    case True{} False{} False{}:
      Unit{}
    case False{} True{} True{}:
      Unit{}
    case False{} True{} False{}:
      Unit{}
    case False{} False{} True{}:
      Unit{}
    case False{} False{} False{}:
      Unit{}

def let.pv(px: Bool, pb: Bool, +rx: S.D, +vx: S.D, -k: S.D -> S.D, -vb: S.D, hx: Pv(px, rx, Sm.ok(vx)), hb: Pv(pb, k(vx), Sm.ok(vb)))
  -> Pv(px && pb, Sm.and(rx, k(S.right(rx))), Sm.ok(vb)):
  match px pb:
    case True{} True{}:
      %Equal.sym(S.D, rx, Sm.ok(vx), hx) : {Sm.and(_, k(S.right(_))) == Sm.ok(vb) : S.D}
      hb
    case True{} False{}:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      Unit{}

def tw.pv(p: Bool, +r1: S.D, +v1: S.D, -k: S.D -> S.D, -v2: S.D, -w: S.D, h1: Pv(p, r1, Sm.ok(v1)), h2: Pv(p, k(v1), Sm.ok(v2)), hw: {v2 == w : S.D})
  -> Pv(p, Sm.and(r1, k(S.right(r1))), Sm.ok(w)):
  match p:
    case True{}:
      %Equal.sym(S.D, r1, Sm.ok(v1), h1) : {Sm.and(_, k(S.right(_))) == Sm.ok(w) : S.D}
      %hw : {k(v1) == Sm.ok(_) : S.D}
      h2
    case False{}:
      Unit{}

# A pure part's value, as a result, is what the part means.
def pv(+fns: List<&2, X.Fn>, e: X.E, +scope: List<&2, Nat>, +x: S.D, +y: S.D)
  -> Pv(Cd.pure(e), Sm.sem(fns, e, scope, S.Pair{x, y}), Sm.ok(S.form(Cd.defs(fns), Cd.val(e, False{}, scope), S.Pair{x, y}))):
  match fns e:
    case fns X.EVar{+id}:
      Equal.cong(S.D, S.D, v => Sm.ok(v), Sm.get(scope, id, S.Pair{x, y}), S.form(Cd.defs(fns), Cd.var(Cd.depth(scope, id)), S.Pair{x, y}),
        Equal.sym(S.D, S.form(Cd.defs(fns), Cd.var(Cd.depth(scope, id)), S.Pair{x, y}), Sm.get(scope, id, S.Pair{x, y}), get.ok(Cd.defs(fns), scope, id, S.Pair{x, y})))
    case fns X.EZero{}:
      {==}
    case fns X.EPair{+a, +b}:
      pair.pv(Cd.pure(a), Cd.pure(b), Sm.sem(fns, a, scope, S.Pair{x, y}), Sm.sem(fns, b, scope, S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(a, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(b, False{}, scope), S.Pair{x, y}), pv(fns, a, scope, x, y), pv(fns, b, scope, x, y))
    case fns X.ELeft{+a}:
      left.pv(Cd.pure(a), Sm.sem(fns, a, scope, S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(a, False{}, scope), S.Pair{x, y}), pv(fns, a, scope, x, y))
    case fns X.ERight{+a}:
      right.pv(Cd.pure(a), Sm.sem(fns, a, scope, S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(a, False{}, scope), S.Pair{x, y}), pv(fns, a, scope, x, y))
    case fns X.EIf{+c, +t, +f}:
      if.pv(Cd.pure(c), Cd.pure(t), Cd.pure(f), Sm.sem(fns, c, scope, S.Pair{x, y}), Sm.sem(fns, t, scope, S.Pair{x, y}), Sm.sem(fns, f, scope, S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(c, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(f, False{}, scope), S.Pair{x, y}), pv(fns, c, scope, x, y), pv(fns, t, scope, x, y), pv(fns, f, scope, x, y))
    case fns X.ELet{+id, +a, +body}:
      let.pv(Cd.pure(a), Cd.pure(body), Sm.sem(fns, a, scope, S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(a, False{}, scope), S.Pair{x, y}), v => Sm.sem(fns, body, id <> scope, S.Pair{v, S.Pair{x, y}}),
        S.form(Cd.defs(fns), Cd.val(body, False{}, id <> scope), S.Pair{S.form(Cd.defs(fns), Cd.val(a, False{}, scope), S.Pair{x, y}), S.Pair{x, y}}), pv(fns, a, scope, x, y), pv(fns, body, id <> scope, S.form(Cd.defs(fns), Cd.val(a, False{}, scope), S.Pair{x, y}), S.Pair{x, y}))
    case fns X.ETwice{+t}:
      tw.pv(Cd.pure(t), Sm.sem(fns, t, scope, S.Pair{x, y}), S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), v => Sm.sem(fns, t, scope, S.Pair{v, y}),
        S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y}), S.form(Cd.defs(fns), S.Then{S.Twice{Cd.val(t, True{}, scope)}, S.Left{}}, S.Pair{x, y}),
        pv(fns, t, scope, x, y), pv(fns, t, scope, S.form(Cd.defs(fns), Cd.val(t, False{}, scope), S.Pair{x, y}), y), tw.val(fns, t, scope, x, y))
    case Nil{} X.EApp{n, arg}:
      Unit{}
    case Con{X.Fn{par, body}, rest} X.EApp{n, arg}:
      Unit{}
    case fns X.EAbort{n, v}:
      Unit{}
    case fns X.ECall{arg}:
      Unit{}

# What a part means is a pair: a result.
def sem.pair(+fns: List<&2, X.Fn>, e: X.E, +scope: List<&2, Nat>, +d: S.D) -> Is.pair(Sm.sem(fns, e, scope, d)):
  match fns e:
    case fns X.EVar{id}:
      Unit{}
    case fns X.EZero{}:
      Unit{}
    case fns X.EPair{+a, +b}:
      and.pair(Sm.sem(fns, a, scope, d), Sm.and(Sm.sem(fns, b, scope, d), Sm.ok(S.Pair{S.right(Sm.sem(fns, a, scope, d)), S.right(Sm.sem(fns, b, scope, d))})), sem.pair(fns, a, scope, d),
        and.pair(Sm.sem(fns, b, scope, d), Sm.ok(S.Pair{S.right(Sm.sem(fns, a, scope, d)), S.right(Sm.sem(fns, b, scope, d))}), sem.pair(fns, b, scope, d), Unit{}))
    case fns X.ELeft{+a}:
      and.pair(Sm.sem(fns, a, scope, d), Sm.ok(S.left(S.right(Sm.sem(fns, a, scope, d)))), sem.pair(fns, a, scope, d), Unit{})
    case fns X.ERight{+a}:
      and.pair(Sm.sem(fns, a, scope, d), Sm.ok(S.right(S.right(Sm.sem(fns, a, scope, d)))), sem.pair(fns, a, scope, d), Unit{})
    case fns X.EIf{+c, +t, +f}:
      and.pair(Sm.sem(fns, c, scope, d), S.pick(S.D, S.right(Sm.sem(fns, c, scope, d)), Sm.sem(fns, t, scope, d), Sm.sem(fns, f, scope, d)), sem.pair(fns, c, scope, d),
        pick.pair(S.right(Sm.sem(fns, c, scope, d)), Sm.sem(fns, t, scope, d), Sm.sem(fns, f, scope, d), sem.pair(fns, t, scope, d), sem.pair(fns, f, scope, d)))
    case fns X.ELet{+id, +a, +body}:
      and.pair(Sm.sem(fns, a, scope, d), Sm.sem(fns, body, id <> scope, S.Pair{S.right(Sm.sem(fns, a, scope, d)), d}), sem.pair(fns, a, scope, d),
        sem.pair(fns, body, id <> scope, S.Pair{S.right(Sm.sem(fns, a, scope, d)), d}))
    case fns X.ETwice{+t}:
      and.pair(Sm.sem(fns, t, scope, d), Sm.sem(fns, t, scope, S.Pair{S.right(Sm.sem(fns, t, scope, d)), S.right(d)}), sem.pair(fns, t, scope, d),
        sem.pair(fns, t, scope, S.Pair{S.right(Sm.sem(fns, t, scope, d)), S.right(d)}))
    case fns X.EAbort{+n, +v}:
      and.pair(Sm.sem(fns, v, scope, d), S.Pair{Sm.num(n), S.right(Sm.sem(fns, v, scope, d))}, sem.pair(fns, v, scope, d), Unit{})
    case fns X.ECall{arg}:
      Unit{}
    case Nil{} X.EApp{n, +arg}:
      and.pair(Sm.sem([], arg, scope, d), Sm.ok(S.Atom{}), sem.pair([], arg, scope, d), Unit{})
    case Con{X.Fn{+par, +body}, +rest} X.EApp{0n, +arg}:
      and.pair(Sm.sem(X.Fn{par, body} <> rest, arg, scope, d), Sm.sem(rest, body, [par], S.Pair{S.right(Sm.sem(X.Fn{par, body} <> rest, arg, scope, d)), S.Atom{}}),
        sem.pair(X.Fn{par, body} <> rest, arg, scope, d), sem.pair(rest, body, [par], S.Pair{S.right(Sm.sem(X.Fn{par, body} <> rest, arg, scope, d)), S.Atom{}}))
    case Con{+fn, +rest} X.EApp{1n++k, +arg}:
      and.pair(Sm.sem(fn <> rest, arg, scope, d), Sm.sem(rest, X.EApp{k, X.EVar{0n}}, [0n], S.Pair{S.right(Sm.sem(fn <> rest, arg, scope, d)), S.Atom{}}),
        sem.pair(fn <> rest, arg, scope, d), sem.pair(rest, X.EApp{k, X.EVar{0n}}, [0n], S.Pair{S.right(Sm.sem(fn <> rest, arg, scope, d)), S.Atom{}}))
