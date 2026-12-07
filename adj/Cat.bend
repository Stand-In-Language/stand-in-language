import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R

# tel-laws and regular Telomare as two categories, and the functor from the
# first to the second.
#
# Laws: the floor's functions (Spec.bend's F), the language tel-laws' nine
# laws are said of. An object is a function f; it means S.mean(f, _), a
# total function on data.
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
# (g, below). Nothing else is needed of Core: no Abort, no Defer that is
# kept as a value, no recursion placeholder.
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

# G. Env is the input.
#   Same        Env
#   Drop        Zero
#   Both{p, q}  Pair{p, q}
#   Left        Left{Env}; Right likewise
#   Then{p, q}  SetEnv{Pair{Defer{0, q}, p}}: q run with p's answer for Env
#   If{t, p, q} the gate switch on t: q where it is 0, p where it is a pair,
#               only the chosen one evaluated (master's lazy shape)
#   Twice{p}    tw applied to p as a function: SetEnv{Pair{Defer{1, tw},
#               Pair{Defer{0, p}, Env}}}, where tw runs the function it
#               is given on its input, and again on the answer. p is
#               written once: a function as a value is how regular
#               Telomare shares code, and G is as big as f is
# A Defer's number means nothing to the machine (but one, which marks a
# refinement check: not 0, not 1); here it says which form wrote it, so
# that G can be read back (Back.bend).
# \f x -> f (f x), with (f, x) for its Env.
def tw() -> Co.V:
  Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VEnv{}}}}}}

def g(f: S.F) -> Co.V:
  match f:
    case S.Same{}:
      Co.VEnv{}
    case S.Drop{}:
      Co.VZero{}
    case S.Both{p, q}:
      Co.VPair{g(p), g(q)}
    case S.Left{}:
      Co.VLeft{Co.VEnv{}}
    case S.Right{}:
      Co.VRight{Co.VEnv{}}
    case S.Then{p, q}:
      Co.VSetEnv{Co.VPair{Co.VDefer{0, g(q)}, g(p)}}
    case S.If{t, p, q}:
      Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, g(t)}}, Co.VPair{g(q), g(p)}}}
    case S.Twice{p}:
      Co.VSetEnv{Co.VPair{Co.VDefer{1, tw()}, Co.VPair{Co.VDefer{0, g(p)}, Co.VEnv{}}}}

# The machine about to evaluate g(f) on d, and about to hand back v.
def ev(f: S.F, d: S.D, ks: List<&2, R.K>, c: R.Cost) -> R.St:
  R.SEval{g(f), Some{emb(d)}, ks, c}

def rt(v: S.D, ks: List<&2, R.K>, c: R.Cost) -> R.St:
  R.SRet{emb(v), ks, c}

# The steps the machine takes over g(f) on d, and m more.
def fuel(f: S.F, +d: S.D, +m: Nat) -> Nat:
  match f:
    case S.Same{}:
      1n+m
    case S.Drop{}:
      1n+m
    case S.Both{p, q}:
      1n+fuel(p, d, 1n+fuel(q, d, 1n+m))
    case S.Left{}:
      1n+1n+1n+m
    case S.Right{}:
      1n+1n+1n+m
    case S.Then{+p, q}:
      1n+1n+1n+1n+fuel(p, d, 1n+1n+fuel(q, S.mean(p, d), m))
    case S.If{+t, p, q}:
      1n+fuel(t, d, 1n+S.pick(Nat, S.mean(t, d), fuel(p, d, m), fuel(q, d, m)))
    case S.Twice{+p}:
      Nat.add(28n, fuel(p, d, 1n+1n+fuel(p, S.mean(p, d), m)))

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

# What the machine has counted from c when, running g(Twice{p}), it is
# about to apply p the first time: 27 steps in (three values, two pairs,
# tw entered, its two looks at f and one at x, the pair (f, x)).
def tw.pre(c: R.Cost) -> R.Cost:
  R.built(R.step(R.step(R.step(R.step(R.step(R.step(R.step(R.step(R.built(R.step(R.built(R.step(R.step(R.step(R.step(c))))))))))))))))

# What the machine has counted when it hands back g(f)'s answer on d, from
# c: its own steps and the nodes it built (the bend branch's Cost, which is
# master's meter).
def cost(f: S.F, +d: S.D, +c: R.Cost) -> R.Cost:
  match f:
    case S.Same{}:
      R.step(c)
    case S.Drop{}:
      R.step(c)
    case S.Both{p, q}:
      R.built(R.step(cost(q, d, cost(p, d, c))))
    case S.Left{}:
      R.step(R.step(c))
    case S.Right{}:
      R.step(R.step(c))
    case S.Then{+p, q}:
      cost(q, S.mean(p, d), R.step(R.built(R.step(cost(p, d, R.step(c))))))
    case S.If{+t, p, q}:
      S.pick(R.Cost, S.mean(t, d), cost(p, d, R.step(R.step(cost(t, d, c)))), cost(q, d, R.step(R.step(cost(t, d, c)))))
    case S.Twice{+p}:
      cost(p, S.mean(p, d), R.step(R.built(R.step(cost(p, d, R.step(tw.pre(c)))))))
