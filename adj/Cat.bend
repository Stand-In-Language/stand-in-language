import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R

# tel-laws and regular Telomare as two categories, and the functor from the
# first to the second.
#
# Laws: the floor's functions (Spec.bend's F: a body and the definitions
# it calls), the language tel-laws' nine laws are said of. An object is a
# function f; it means S.mean(f, _), a total function on data.
#
# Core: regular Telomare's runnable core (closer/tel/Core.bend's V: Zero,
# Pair, Env, SetEnv, Defer, Gate, Left, Right, Abort), the `bend` branch's
# own type, with that branch's own reference evaluator
# (closer/tel/Reference.bend, a machine that takes a step at a time). An
# object is a term x, read as a function's body: it is run with its Env
# bound to the input. It answers w on d when the machine, given steps
# enough, ends with w (Ans, below); it may also abort, break, or (unsized)
# never end, so a term means a partial function.
#
# Both are preorders: p is below q when q answers what p answers. In Laws
# that is "means the same" (every function answers everywhere); in Core it
# is not symmetric.
#
# G : Laws -> Core writes a floor function as a core term, form by form
# (g, below), and its definitions as functions kept as values (genv): a
# call applies one. Nothing else is needed of Core: no Abort, no recursion
# placeholder.
#
# For master this is a model: Reference.bend is the bend branch's port of
# master's Telomare.Eval.Reference, held to master's own step counts by
# that branch's goldens. For the bend branch it is the code itself.

# Data, as the core has it.
def emb(d: S.D) -> Co.V:
  match d:
    case S.Atom{}:
      Co.VZero{}
    case S.Pair{a, b}:
      Co.VPair{emb(a), emb(b)}

# G, of a form. Its Env is a pair: the input, and the definitions it may
# call (each a function as a value, the first one first; 0 where there are
# no more).
#   Same        Left{Env}
#   Drop        Zero
#   Both{p, q}  Pair{p, q}
#   Left        Left{Left{Env}}; Right likewise
#   Then{p, q}  SetEnv{Pair{Defer{0, q}, Pair{p, Right{Env}}}}: q run on
#               p's answer, with the same definitions
#   If{t, p, q} the gate switch on t: q where it is 0, p where it is a pair,
#               only the chosen one evaluated (master's lazy shape)
#   Twice{p}    tw applied to p as a function: SetEnv{Pair{Defer{1, tw},
#               Pair{Defer{0, p}, Env}}}, where tw runs the function it
#               is given on the input, and again on the answer. p is
#               written once
#   Call{0}     the first definition, applied to the input and the
#               definitions after it; 0 where there is none (a gate on
#               the definitions), as the floor says of a call of nothing
#   Call{n+1}   Call{n}, run with the definitions after the first
# A function as a value is how regular Telomare shares code; G is as big
# as f is, calls kept as calls. A Defer's number means nothing to the
# machine (but one, which marks a refinement check: not 0 to 3); here it
# says which form wrote it, so that G can be read back (Back.bend).

# \f x -> f (f x), with (f, (x, definitions)) for its Env.
def tw() -> Co.V:
  Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}},
    Co.VPair{Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VEnv{}}}}, Co.VRight{Co.VRight{Co.VEnv{}}}}}}

# The input, with the definitions after the first.
def later() -> Co.V:
  Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VRight{Co.VEnv{}}}}

# The first definition applied, where there is one.
def first() -> Co.V:
  Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, Co.VRight{Co.VEnv{}}}},
    Co.VPair{Co.VZero{}, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VRight{Co.VEnv{}}}, later()}}}}}

def gcall(n: Nat) -> Co.V:
  match n:
    case 0n:
      Co.VSetEnv{Co.VPair{Co.VDefer{2, first()}, Co.VEnv{}}}
    case 1n+k:
      Co.VSetEnv{Co.VPair{Co.VDefer{3, gcall(k)}, later()}}

def g(f: S.Form) -> Co.V:
  match f:
    case S.Same{}:
      Co.VLeft{Co.VEnv{}}
    case S.Drop{}:
      Co.VZero{}
    case S.Both{p, q}:
      Co.VPair{g(p), g(q)}
    case S.Left{}:
      Co.VLeft{Co.VLeft{Co.VEnv{}}}
    case S.Right{}:
      Co.VRight{Co.VLeft{Co.VEnv{}}}
    case S.Then{p, q}:
      Co.VSetEnv{Co.VPair{Co.VDefer{0, g(q)}, Co.VPair{g(p), Co.VRight{Co.VEnv{}}}}}
    case S.If{t, p, q}:
      Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, g(t)}}, Co.VPair{g(q), g(p)}}}
    case S.Twice{p}:
      Co.VSetEnv{Co.VPair{Co.VDefer{1, tw()}, Co.VPair{Co.VDefer{0, g(p)}, Co.VEnv{}}}}
    case S.Call{n}:
      gcall(n)

# The definitions, as the core has them: each a function as a value.
def genv(ds: List<&2, S.Form>) -> Co.V:
  match ds:
    case Nil{}:
      Co.VZero{}
    case Con{h, rest}:
      Co.VPair{Co.VDefer{0, g(h)}, genv(rest)}

# G, of a function: its body, run on the input and its definitions.
def G(f: S.F) -> Co.V:
  match f:
    case S.F{ds, body}:
      Co.VSetEnv{Co.VPair{Co.VDefer{0, g(body)}, Co.VPair{Co.VEnv{}, genv(ds)}}}

# What a form runs with: the input and the definitions.
def env(d: S.D, ds: List<&2, S.Form>) -> Maybe<&2, Co.V>:
  Some{Co.VPair{emb(d), genv(ds)}}

# The machine about to evaluate g(f) on d, and about to hand back v.
def ev(ds: List<&2, S.Form>, f: S.Form, d: S.D, ks: List<&2, R.K>, c: R.Cost) -> R.St:
  R.SEval{g(f), env(d, ds), ks, c}

def rt(v: S.D, ks: List<&2, R.K>, c: R.Cost) -> R.St:
  R.SRet{emb(v), ks, c}

# The steps a call takes where there are no definitions, and m more.
def nfuel(n: Nat, +m: Nat) -> Nat:
  match n:
    case 0n:
      Nat.add(13n, m)
    case 1n+k:
      Nat.add(17n, nfuel(k, m))

# The steps the machine takes over g(f) on d, and m more.
def fuel(+ds: List<&2, S.Form>, f: S.Form, +d: S.D, +m: Nat) -> Nat:
  match ds f:
    case ds S.Same{}:
      Nat.add(3n, m)
    case ds S.Drop{}:
      1n+m
    case ds S.Both{p, q}:
      1n+fuel(ds, p, d, 1n+fuel(ds, q, d, 1n+m))
    case ds S.Left{}:
      Nat.add(5n, m)
    case ds S.Right{}:
      Nat.add(5n, m)
    case ds S.Then{+p, q}:
      Nat.add(5n, fuel(ds, p, d, Nat.add(7n, fuel(ds, q, S.form(ds, p, d), m))))
    case ds S.If{+t, p, q}:
      1n+fuel(ds, t, d, 1n+S.pick(Nat, S.form(ds, t, d), fuel(ds, p, d, m), fuel(ds, q, d, m)))
    case ds S.Twice{+p}:
      Nat.add(29n, fuel(ds, p, d, Nat.add(9n, fuel(ds, p, S.form(ds, p, d), m))))
    case Nil{} S.Call{n}:
      nfuel(n, m)
    case Con{h, rest} S.Call{0n}:
      Nat.add(33n, fuel(rest, h, d, m))
    case Con{h, rest} S.Call{1n+k}:
      Nat.add(17n, fuel(rest, S.Call{k}, d, m))

# x, run with d for its Env, answers w: the machine, given n steps, ends
# with w.
def Ans(x: Co.V, d: S.D, w: Co.V) -> Type:
  &n: Nat -> &c: R.Cost -> {R.run.go(n, R.SEval{x, Some{emb(d)}, [], R.cost.none()}) == R.SDone{w, c} : R.St}

# Laws' order: q means what p means.
def Le.l(p: S.F, q: S.F) -> Type:
  @d: S.D -> {S.mean(p, d) == S.mean(q, d) : S.D}

# Core's order: y answers what x answers.
def Le.c(x: Co.V, y: Co.V) -> Type:
  @d: S.D -> @w: Co.V -> Ans(x, d, w) -> Ans(y, d, w)

# What the machine counts (the bend branch's Cost, which is master's
# meter): a step, a node built.
def s3(c: R.Cost) -> R.Cost:
  R.step(R.step(R.step(c)))

def pb(c: R.Cost) -> R.Cost:
  R.built(R.step(c))

# A function's value and its argument paired, and the function entered:
# Then's, and Twice's (whose argument is one projection further).
def app(c: R.Cost) -> R.Cost:
  R.step(pb(pb(R.step(R.step(c)))))

def app2(c: R.Cost) -> R.Cost:
  R.step(pb(pb(s3(c))))

# What the machine has counted, running g(Twice{p}), when it is about to
# apply p the first time: 29 steps in.
def tw.pre(c: R.Cost) -> R.Cost:
  R.step(pb(s3(s3(app2(c)))))

# Call{0}, up to its gate; then up to the first definition entered.
def c0.gate(c: R.Cost) -> R.Cost:
  R.step(R.step(s3(pb(R.step(R.step(c))))))

def c0.pre(c: R.Cost) -> R.Cost:
  R.step(pb(pb(s3(s3(R.step(R.step(c0.gate(c))))))))

# Call{n+1}, up to Call{n} entered.
def c1.pre(c: R.Cost) -> R.Cost:
  R.step(pb(pb(s3(s3(c)))))

def ncost(n: Nat, c: R.Cost) -> R.Cost:
  match n:
    case 0n:
      R.step(c0.gate(c))
    case 1n+k:
      ncost(k, c1.pre(c))

# What the machine has counted when it hands back g(f)'s answer on d, from
# c: its own steps and the nodes it built.
def cost(+ds: List<&2, S.Form>, f: S.Form, +d: S.D, +c: R.Cost) -> R.Cost:
  match ds f:
    case ds S.Same{}:
      R.step(R.step(c))
    case ds S.Drop{}:
      R.step(c)
    case ds S.Both{p, q}:
      pb(cost(ds, q, d, cost(ds, p, d, c)))
    case ds S.Left{}:
      s3(c)
    case ds S.Right{}:
      s3(c)
    case ds S.Then{+p, q}:
      cost(ds, q, S.form(ds, p, d), app(cost(ds, p, d, R.step(c))))
    case ds S.If{+t, p, q}:
      S.pick(R.Cost, S.form(ds, t, d), cost(ds, p, d, R.step(R.step(cost(ds, t, d, c)))), cost(ds, q, d, R.step(R.step(cost(ds, t, d, c)))))
    case ds S.Twice{+p}:
      cost(ds, p, S.form(ds, p, d), app2(cost(ds, p, d, tw.pre(c))))
    case Nil{} S.Call{n}:
      ncost(n, c)
    case Con{h, rest} S.Call{0n}:
      cost(rest, h, d, c0.pre(c))
    case Con{h, rest} S.Call{1n+k}:
      cost(rest, S.Call{k}, d, c1.pre(c))

# The definitions evaluated: they are values, the machine walks them.
def dfuel(ds: List<&2, S.Form>, +m: Nat) -> Nat:
  match ds:
    case Nil{}:
      1n+m
    case Con{h, rest}:
      Nat.add(3n, dfuel(rest, 1n+m))

def dcost(ds: List<&2, S.Form>, c: R.Cost) -> R.Cost:
  match ds:
    case Nil{}:
      R.step(c)
    case Con{h, rest}:
      pb(dcost(rest, R.step(c)))

# The same for a function: G(f) on d.
def Fuel(f: S.F, +d: S.D, +m: Nat) -> Nat:
  match f:
    case S.F{+ds, body}:
      Nat.add(7n, dfuel(ds, Nat.add(3n, fuel(ds, body, d, m))))

def Cost(f: S.F, +d: S.D, +c: R.Cost) -> R.Cost:
  match f:
    case S.F{+ds, body}:
      cost(ds, body, d, R.step(pb(pb(dcost(ds, R.step(R.step(c)))))))

# The machine about to run x on d.
def at(x: Co.V, d: S.D) -> R.St:
  R.SEval{x, Some{emb(d)}, [], R.cost.none()}
