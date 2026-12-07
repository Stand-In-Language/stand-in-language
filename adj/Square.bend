import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R
import ./Cat.bend as C

# G's square: regular Telomare's reference machine, run on G(f) with d for
# its Env, hands back what the floor says f means on d. Proved for every f
# and every d, by induction on f; the machine is the bend branch's own
# (closer/tel/Reference.bend: eval, ret, apply, chose, project, run.go),
# stepped by the checker.
#
#   sim     from any point of a run: the machine, about to evaluate G(f)
#           with ks left to do, after fuel(f, d, m) steps is about to hand
#           emb(mean(f, d)) to ks, with m steps left.
#   square  a whole run of G(f) on d ends with emb(mean(f, d)).

# A function applied to data runs its body with the data for its Env (the
# machine looks at the argument first: an abort there is what is left).
def app0(x: S.D, -body: Co.V, -ks: List<&2, R.K>, -c: R.Cost) -> {R.apply(Co.VDefer{0, body}, C.emb(x), ks, c) == R.SEval{body, Some{C.emb(x)}, ks, R.step(c)} : R.St}:
  match x:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

# Left and Right: three steps, the last a projection of the input.
def left.case(d: S.D, -ks: List<&2, R.K>, -c: R.Cost, -m: Nat) -> {R.run.go(1n+1n+1n+m, C.ev(S.Left{}, d, ks, c)) == R.run.go(m, C.rt(S.left(d), ks, R.step(R.step(c)))) : R.St}:
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

def right.case(d: S.D, -ks: List<&2, R.K>, -c: R.Cost, -m: Nat) -> {R.run.go(1n+1n+1n+m, C.ev(S.Right{}, d, ks, c)) == R.run.go(m, C.rt(S.right(d), ks, R.step(R.step(c)))) : R.St}:
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      {==}

# The gate, once its test has answered mt: the machine goes on with the
# branch the floor's If takes, and with that branch's run.
def gate(mt: S.D, -fp: Nat, -fq: Nat, -gp: Co.V, -gq: Co.V, -e: Co.V, -ks: List<&2, R.K>, -ct: R.Cost, -m: Nat, -mp: S.D, -mq: S.D,
  -cp: R.Cost, -cq: R.Cost,
  hp: {R.run.go(fp, R.SEval{gp, Some{e}, ks, R.step(R.step(ct))}) == R.run.go(m, R.SRet{C.emb(mp), ks, cp}) : R.St},
  hq: {R.run.go(fq, R.SEval{gq, Some{e}, ks, R.step(R.step(ct))}) == R.run.go(m, R.SRet{C.emb(mq), ks, cq}) : R.St})
  -> {R.run.go(1n+S.pick(Nat, mt, fp, fq), R.SRet{C.emb(mt), R.KGate{gq, gp, Some{e}} <> ks, ct}) == R.run.go(m, R.SRet{C.emb(S.pick(S.D, mt, mp, mq)), ks, S.pick(R.Cost, mt, cp, cq)}) : R.St}:
  match mt:
    case S.Atom{}:
      hq
    case S.Pair{a, b}:
      hp

# From any point of a run.
def sim(f: S.F, +d: S.D, +ks: List<&2, R.K>, +c: R.Cost, +m: Nat) -> {R.run.go(C.fuel(f, d, m), C.ev(f, d, ks, c)) == R.run.go(m, C.rt(S.mean(f, d), ks, C.cost(f, d, c))) : R.St}:
  match f:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Both{+p, +q}:
      Equal.trans(R.St,
        R.run.go(C.fuel(p, d, 1n+C.fuel(q, d, 1n+m)), C.ev(p, d, R.KPairA{C.g(q), Some{C.emb(d)}} <> ks, c)),
        R.run.go(1n+C.fuel(q, d, 1n+m), C.rt(S.mean(p, d), R.KPairA{C.g(q), Some{C.emb(d)}} <> ks, C.cost(p, d, c))),
        R.run.go(m, C.rt(S.Pair{S.mean(p, d), S.mean(q, d)}, ks, R.built(R.step(C.cost(q, d, C.cost(p, d, c)))))),
        sim(p, d, R.KPairA{C.g(q), Some{C.emb(d)}} <> ks, c, 1n+C.fuel(q, d, 1n+m)),
        sim(q, d, R.KPairB{C.emb(S.mean(p, d))} <> ks, C.cost(p, d, c), 1n+m))
    case S.Left{}:
      left.case(d, ks, c, m)
    case S.Right{}:
      right.case(d, ks, c, m)
    case S.Then{+p, +q}:
      Equal.trans(R.St,
        R.run.go(C.fuel(p, d, 1n+1n+C.fuel(q, S.mean(p, d), m)), C.ev(p, d, R.KPairB{Co.VDefer{0, C.g(q)}} <> R.KSetEnv{} <> ks, R.step(c))),
        R.run.go(C.fuel(q, S.mean(p, d), m), R.apply(Co.VDefer{0, C.g(q)}, C.emb(S.mean(p, d)), ks, R.built(R.step(C.cost(p, d, R.step(c)))))),
        R.run.go(m, C.rt(S.mean(q, S.mean(p, d)), ks, C.cost(q, S.mean(p, d), R.step(R.built(R.step(C.cost(p, d, R.step(c)))))))),
        sim(p, d, R.KPairB{Co.VDefer{0, C.g(q)}} <> R.KSetEnv{} <> ks, R.step(c), 1n+1n+C.fuel(q, S.mean(p, d), m)),
        Equal.trans(R.St,
          R.run.go(C.fuel(q, S.mean(p, d), m), R.apply(Co.VDefer{0, C.g(q)}, C.emb(S.mean(p, d)), ks, R.built(R.step(C.cost(p, d, R.step(c)))))),
          R.run.go(C.fuel(q, S.mean(p, d), m), C.ev(q, S.mean(p, d), ks, R.step(R.built(R.step(C.cost(p, d, R.step(c))))))),
          R.run.go(m, C.rt(S.mean(q, S.mean(p, d)), ks, C.cost(q, S.mean(p, d), R.step(R.built(R.step(C.cost(p, d, R.step(c)))))))),
          Equal.cong(R.St, R.St, s => R.run.go(C.fuel(q, S.mean(p, d), m), s),
            R.apply(Co.VDefer{0, C.g(q)}, C.emb(S.mean(p, d)), ks, R.built(R.step(C.cost(p, d, R.step(c))))),
            C.ev(q, S.mean(p, d), ks, R.step(R.built(R.step(C.cost(p, d, R.step(c)))))),
            app0(S.mean(p, d), C.g(q), ks, R.built(R.step(C.cost(p, d, R.step(c)))))),
          sim(q, S.mean(p, d), ks, R.step(R.built(R.step(C.cost(p, d, R.step(c))))), m)))
    case S.If{+t, +p, +q}:
      Equal.trans(R.St,
        R.run.go(C.fuel(t, d, 1n+S.pick(Nat, S.mean(t, d), C.fuel(p, d, m), C.fuel(q, d, m))), C.ev(t, d, R.KGate{C.g(q), C.g(p), Some{C.emb(d)}} <> ks, c)),
        R.run.go(1n+S.pick(Nat, S.mean(t, d), C.fuel(p, d, m), C.fuel(q, d, m)), C.rt(S.mean(t, d), R.KGate{C.g(q), C.g(p), Some{C.emb(d)}} <> ks, C.cost(t, d, c))),
        R.run.go(m, C.rt(S.pick(S.D, S.mean(t, d), S.mean(p, d), S.mean(q, d)), ks,
          S.pick(R.Cost, S.mean(t, d), C.cost(p, d, R.step(R.step(C.cost(t, d, c)))), C.cost(q, d, R.step(R.step(C.cost(t, d, c))))))),
        sim(t, d, R.KGate{C.g(q), C.g(p), Some{C.emb(d)}} <> ks, c, 1n+S.pick(Nat, S.mean(t, d), C.fuel(p, d, m), C.fuel(q, d, m))),
        gate(S.mean(t, d), C.fuel(p, d, m), C.fuel(q, d, m), C.g(p), C.g(q), C.emb(d), ks, C.cost(t, d, c), m, S.mean(p, d), S.mean(q, d),
          C.cost(p, d, R.step(R.step(C.cost(t, d, c)))), C.cost(q, d, R.step(R.step(C.cost(t, d, c)))),
          sim(p, d, ks, R.step(R.step(C.cost(t, d, c))), m),
          sim(q, d, ks, R.step(R.step(C.cost(t, d, c))), m)))
    case S.Twice{+p}:
      Equal.trans(R.St,
        R.run.go(C.fuel(p, d, 1n+1n+C.fuel(p, S.mean(p, d), m)), R.apply(Co.VDefer{0, C.g(p)}, C.emb(d), R.KPairB{Co.VDefer{0, C.g(p)}} <> R.KSetEnv{} <> ks, C.tw.pre(c))),
        R.run.go(C.fuel(p, d, 1n+1n+C.fuel(p, S.mean(p, d), m)), C.ev(p, d, R.KPairB{Co.VDefer{0, C.g(p)}} <> R.KSetEnv{} <> ks, R.step(C.tw.pre(c)))),
        R.run.go(m, C.rt(S.mean(p, S.mean(p, d)), ks, C.cost(p, S.mean(p, d), R.step(R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c))))))))),
        Equal.cong(R.St, R.St, s => R.run.go(C.fuel(p, d, 1n+1n+C.fuel(p, S.mean(p, d), m)), s),
          R.apply(Co.VDefer{0, C.g(p)}, C.emb(d), R.KPairB{Co.VDefer{0, C.g(p)}} <> R.KSetEnv{} <> ks, C.tw.pre(c)),
          C.ev(p, d, R.KPairB{Co.VDefer{0, C.g(p)}} <> R.KSetEnv{} <> ks, R.step(C.tw.pre(c))),
          app0(d, C.g(p), R.KPairB{Co.VDefer{0, C.g(p)}} <> R.KSetEnv{} <> ks, C.tw.pre(c))),
        Equal.trans(R.St,
          R.run.go(C.fuel(p, d, 1n+1n+C.fuel(p, S.mean(p, d), m)), C.ev(p, d, R.KPairB{Co.VDefer{0, C.g(p)}} <> R.KSetEnv{} <> ks, R.step(C.tw.pre(c)))),
          R.run.go(C.fuel(p, S.mean(p, d), m), R.apply(Co.VDefer{0, C.g(p)}, C.emb(S.mean(p, d)), ks, R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c))))))),
          R.run.go(m, C.rt(S.mean(p, S.mean(p, d)), ks, C.cost(p, S.mean(p, d), R.step(R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c))))))))),
          sim(p, d, R.KPairB{Co.VDefer{0, C.g(p)}} <> R.KSetEnv{} <> ks, R.step(C.tw.pre(c)), 1n+1n+C.fuel(p, S.mean(p, d), m)),
          Equal.trans(R.St,
            R.run.go(C.fuel(p, S.mean(p, d), m), R.apply(Co.VDefer{0, C.g(p)}, C.emb(S.mean(p, d)), ks, R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c))))))),
            R.run.go(C.fuel(p, S.mean(p, d), m), C.ev(p, S.mean(p, d), ks, R.step(R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c)))))))),
            R.run.go(m, C.rt(S.mean(p, S.mean(p, d)), ks, C.cost(p, S.mean(p, d), R.step(R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c))))))))),
            Equal.cong(R.St, R.St, s => R.run.go(C.fuel(p, S.mean(p, d), m), s),
              R.apply(Co.VDefer{0, C.g(p)}, C.emb(S.mean(p, d)), ks, R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c)))))),
              C.ev(p, S.mean(p, d), ks, R.step(R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c))))))),
              app0(S.mean(p, d), C.g(p), ks, R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c))))))),
            sim(p, S.mean(p, d), ks, R.step(R.built(R.step(C.cost(p, d, R.step(C.tw.pre(c)))))), m))))

# The square: a whole run of G(f) on d ends with what f means on d. One
# more step than sim's, to end.
def square(f: S.F, +d: S.D) -> {R.run.go(C.fuel(f, d, 1n), R.SEval{C.g(f), Some{C.emb(d)}, [], R.cost.none()}) == R.SDone{C.emb(S.mean(f, d)), C.cost(f, d, R.cost.none())} : R.St}:
  sim(f, d, [], R.cost.none(), 1n)
