import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R
import ./Cat.bend as C

# G's square: regular Telomare's reference machine, run on G(f) with d for
# its Env, hands back what the floor says f means on d. Proved for every f
# and every d, by induction on the definitions and the form, as the floor
# itself is defined; the machine is the bend branch's own
# (closer/tel/Reference.bend: eval, ret, apply, chose, project, run.go),
# stepped by the checker.
#
#   sim     from any point of a run: the machine, about to evaluate g(f)
#           on d and the definitions ds, with ks left to do, after
#           fuel(ds, f, d, m) steps is about to hand emb(form(ds, f, d))
#           to ks, with m steps left.
#   square  a whole run of G(f) on d ends with emb(mean(f, d)).

# Left and Right: five steps, the last a projection of the input.
def left.case(d: S.D, -ds: List<&2, S.Form>, -ks: List<&2, R.K>, -c: R.Cost, -m: Nat) -> {R.run.go(Nat.add(5n, m), C.ev(ds, S.Left{}, d, ks, c)) == R.run.go(m, C.rt(S.left(d), ks, C.s3(c))) : R.St}:
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

def right.case(d: S.D, -ds: List<&2, S.Form>, -ks: List<&2, R.K>, -c: R.Cost, -m: Nat) -> {R.run.go(Nat.add(5n, m), C.ev(ds, S.Right{}, d, ks, c)) == R.run.go(m, C.rt(S.right(d), ks, C.s3(c))) : R.St}:
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

# The gate, once its test has answered mt: the machine goes on with the
# branch the floor's If takes, and with that branch's run.
def gate(mt: S.D, -fp: Nat, -fq: Nat, -gp: Co.V, -gq: Co.V, -e: Maybe<&2, Co.V>, -ks: List<&2, R.K>, -ct: R.Cost, -m: Nat, -mp: S.D, -mq: S.D,
  -cp: R.Cost, -cq: R.Cost,
  hp: {R.run.go(fp, R.SEval{gp, e, ks, R.step(R.step(ct))}) == R.run.go(m, R.SRet{C.emb(mp), ks, cp}) : R.St},
  hq: {R.run.go(fq, R.SEval{gq, e, ks, R.step(R.step(ct))}) == R.run.go(m, R.SRet{C.emb(mq), ks, cq}) : R.St})
  -> {R.run.go(1n+S.pick(Nat, mt, fp, fq), R.SRet{C.emb(mt), R.KGate{gq, gp, e} <> ks, ct}) == R.run.go(m, R.SRet{C.emb(S.pick(S.D, mt, mp, mq)), ks, S.pick(R.Cost, mt, cp, cq)}) : R.St}:
  match mt:
    case S.Atom{}:
      hq
    case S.Pair{a, b}:
      hp

# A call where there are no definitions: 0, whatever is called.
def call.nil(n: Nat, -d: S.D, -ks: List<&2, R.K>, -c: R.Cost, -m: Nat) -> {R.run.go(C.nfuel(n, m), R.SEval{C.gcall(n), C.env(d, []), ks, c}) == R.run.go(m, R.SRet{Co.VZero{}, ks, C.ncost(n, c)}) : R.St}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      call.nil(k, d, ks, C.c1.pre(c), m)

# What is left to do when Twice{p} applies p the first time: the
# definitions for the second pair, the pair, the second application.
def tw.ks(+ds: List<&2, S.Form>, +p: S.Form, +d: S.D, ks: List<&2, R.K>) -> List<&2, R.K>:
  R.KPairA{Co.VRight{Co.VRight{Co.VEnv{}}}, Some{Co.VPair{Co.VDefer{0, C.g(p)}, Co.VPair{C.emb(d), C.genv(ds)}}}} <> R.KPairB{Co.VDefer{0, C.g(p)}} <> R.KSetEnv{} <> ks

# From any point of a run.
def sim(+ds: List<&2, S.Form>, f: S.Form, +d: S.D, +ks: List<&2, R.K>, +c: R.Cost, +m: Nat) -> {R.run.go(C.fuel(ds, f, d, m), C.ev(ds, f, d, ks, c)) == R.run.go(m, C.rt(S.form(ds, f, d), ks, C.cost(ds, f, d, c))) : R.St}:
  match ds f:
    case ds S.Same{}:
      {==}
    case ds S.Drop{}:
      {==}
    case ds S.Both{+p, +q}:
      Equal.trans(R.St,
        R.run.go(C.fuel(ds, p, d, 1n+C.fuel(ds, q, d, 1n+m)), C.ev(ds, p, d, R.KPairA{C.g(q), C.env(d, ds)} <> ks, c)),
        R.run.go(1n+C.fuel(ds, q, d, 1n+m), C.rt(S.form(ds, p, d), R.KPairA{C.g(q), C.env(d, ds)} <> ks, C.cost(ds, p, d, c))),
        R.run.go(m, C.rt(S.Pair{S.form(ds, p, d), S.form(ds, q, d)}, ks, C.pb(C.cost(ds, q, d, C.cost(ds, p, d, c))))),
        sim(ds, p, d, R.KPairA{C.g(q), C.env(d, ds)} <> ks, c, 1n+C.fuel(ds, q, d, 1n+m)),
        sim(ds, q, d, R.KPairB{C.emb(S.form(ds, p, d))} <> ks, C.cost(ds, p, d, c), 1n+m))
    case ds S.Left{}:
      left.case(d, ds, ks, c, m)
    case ds S.Right{}:
      right.case(d, ds, ks, c, m)
    case ds S.Then{+p, +q}:
      Equal.trans(R.St,
        R.run.go(C.fuel(ds, p, d, Nat.add(7n, C.fuel(ds, q, S.form(ds, p, d), m))),
          C.ev(ds, p, d, R.KPairA{Co.VRight{Co.VEnv{}}, C.env(d, ds)} <> R.KPairB{Co.VDefer{0, C.g(q)}} <> R.KSetEnv{} <> ks, R.step(c))),
        R.run.go(C.fuel(ds, q, S.form(ds, p, d), m), C.ev(ds, q, S.form(ds, p, d), ks, C.app(C.cost(ds, p, d, R.step(c))))),
        R.run.go(m, C.rt(S.form(ds, q, S.form(ds, p, d)), ks, C.cost(ds, q, S.form(ds, p, d), C.app(C.cost(ds, p, d, R.step(c)))))),
        sim(ds, p, d, R.KPairA{Co.VRight{Co.VEnv{}}, C.env(d, ds)} <> R.KPairB{Co.VDefer{0, C.g(q)}} <> R.KSetEnv{} <> ks, R.step(c),
          Nat.add(7n, C.fuel(ds, q, S.form(ds, p, d), m))),
        sim(ds, q, S.form(ds, p, d), ks, C.app(C.cost(ds, p, d, R.step(c))), m))
    case ds S.If{+t, +p, +q}:
      Equal.trans(R.St,
        R.run.go(C.fuel(ds, t, d, 1n+S.pick(Nat, S.form(ds, t, d), C.fuel(ds, p, d, m), C.fuel(ds, q, d, m))), C.ev(ds, t, d, R.KGate{C.g(q), C.g(p), C.env(d, ds)} <> ks, c)),
        R.run.go(1n+S.pick(Nat, S.form(ds, t, d), C.fuel(ds, p, d, m), C.fuel(ds, q, d, m)), C.rt(S.form(ds, t, d), R.KGate{C.g(q), C.g(p), C.env(d, ds)} <> ks, C.cost(ds, t, d, c))),
        R.run.go(m, C.rt(S.pick(S.D, S.form(ds, t, d), S.form(ds, p, d), S.form(ds, q, d)), ks,
          S.pick(R.Cost, S.form(ds, t, d), C.cost(ds, p, d, R.step(R.step(C.cost(ds, t, d, c)))), C.cost(ds, q, d, R.step(R.step(C.cost(ds, t, d, c))))))),
        sim(ds, t, d, R.KGate{C.g(q), C.g(p), C.env(d, ds)} <> ks, c, 1n+S.pick(Nat, S.form(ds, t, d), C.fuel(ds, p, d, m), C.fuel(ds, q, d, m))),
        gate(S.form(ds, t, d), C.fuel(ds, p, d, m), C.fuel(ds, q, d, m), C.g(p), C.g(q), C.env(d, ds), ks, C.cost(ds, t, d, c), m, S.form(ds, p, d), S.form(ds, q, d),
          C.cost(ds, p, d, R.step(R.step(C.cost(ds, t, d, c)))), C.cost(ds, q, d, R.step(R.step(C.cost(ds, t, d, c)))),
          sim(ds, p, d, ks, R.step(R.step(C.cost(ds, t, d, c))), m),
          sim(ds, q, d, ks, R.step(R.step(C.cost(ds, t, d, c))), m)))
    case ds S.Twice{+p}:
      Equal.trans(R.St,
        R.run.go(C.fuel(ds, p, d, Nat.add(9n, C.fuel(ds, p, S.form(ds, p, d), m))), C.ev(ds, p, d, tw.ks(ds, p, d, ks), C.tw.pre(c))),
        R.run.go(C.fuel(ds, p, S.form(ds, p, d), m), C.ev(ds, p, S.form(ds, p, d), ks, C.app2(C.cost(ds, p, d, C.tw.pre(c))))),
        R.run.go(m, C.rt(S.form(ds, p, S.form(ds, p, d)), ks, C.cost(ds, p, S.form(ds, p, d), C.app2(C.cost(ds, p, d, C.tw.pre(c)))))),
        sim(ds, p, d, tw.ks(ds, p, d, ks), C.tw.pre(c), Nat.add(9n, C.fuel(ds, p, S.form(ds, p, d), m))),
        sim(ds, p, S.form(ds, p, d), ks, C.app2(C.cost(ds, p, d, C.tw.pre(c))), m))
    case Nil{} S.Call{n}:
      call.nil(n, d, ks, c, m)
    case Con{+h, +rest} S.Call{0n}:
      sim(rest, h, d, ks, C.c0.pre(c), m)
    case Con{+h, +rest} S.Call{1n+k}:
      sim(rest, S.Call{k}, d, ks, C.c1.pre(c), m)

# The definitions are values: the machine, about to evaluate them, hands
# them back.
def defs.run(ds: List<&2, S.Form>, -e: Maybe<&2, Co.V>, -ks: List<&2, R.K>, -c: R.Cost, -m: Nat) -> {R.run.go(C.dfuel(ds, m), R.SEval{C.genv(ds), e, ks, c}) == R.run.go(m, R.SRet{C.genv(ds), ks, C.dcost(ds, c)}) : R.St}:
  match ds:
    case Nil{}:
      {==}
    case Con{h, rest}:
      defs.run(rest, e, R.KPairB{Co.VDefer{0, C.g(h)}} <> ks, R.step(c), 1n+m)

# The square: a whole run of G(f) on d ends with what f means on d. One
# more step than sim's, to end.
def square(f: S.F, +d: S.D) -> {R.run.go(C.Fuel(f, d, 1n), C.at(C.G(f), d)) == R.SDone{C.emb(S.mean(f, d)), C.Cost(f, d, R.cost.none())} : R.St}:
  match f:
    case S.F{+ds, +body}:
      Equal.trans(R.St,
        R.run.go(C.dfuel(ds, Nat.add(3n, C.fuel(ds, body, d, 1n))),
          R.SEval{C.genv(ds), Some{C.emb(d)}, R.KPairB{C.emb(d)} <> R.KPairB{Co.VDefer{0, C.g(body)}} <> R.KSetEnv{} <> [], R.step(R.step(R.cost.none()))}),
        R.run.go(C.fuel(ds, body, d, 1n), C.ev(ds, body, d, [], R.step(C.pb(C.pb(C.dcost(ds, R.step(R.step(R.cost.none())))))))),
        R.SDone{C.emb(S.form(ds, body, d)), C.cost(ds, body, d, R.step(C.pb(C.pb(C.dcost(ds, R.step(R.step(R.cost.none())))))))},
        defs.run(ds, Some{C.emb(d)}, R.KPairB{C.emb(d)} <> R.KPairB{Co.VDefer{0, C.g(body)}} <> R.KSetEnv{} <> [], R.step(R.step(R.cost.none())), Nat.add(3n, C.fuel(ds, body, d, 1n))),
        sim(ds, body, d, [], R.step(C.pb(C.pb(C.dcost(ds, R.step(R.step(R.cost.none())))))), 1n))
