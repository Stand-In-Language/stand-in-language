import Base
import ./tel/Loc.bend as L
import ./tel/Term.bend as T
import ./Expr.bend as X

# F: from regular Telomare's lambda term (T.Term2, what the `bend` branch's
# own front end hands over) to a first-order expression (Expr.bend), which
# Code.bend turns into the floor.
#
# The floor has no functions as values, so every function is used up here,
# while the program is read: this is a partial evaluator. It runs the term
# with what is known before any input (functions, pairs, numbers, texts),
# and writes down, as an expression over the input, only what depends on
# it. What it meets on the way:
#
#   \x -> e, f x          the function is applied here; nothing is left of it
#   $n                    f applied n times, written out
#   if c then a else b    chosen here where c is known; an If where it is not
#   {t, r, b}             unrolled here while its test is known; where the
#                         test depends on the input, a loop (below)
#   x : check             x, and where the check's answer is 0 the run of
#                         this iteration ends there (Expr.bend's EAbort);
#                         `abort` and a case no pattern matches likewise
#
# A recursion {t, r, b} whose test depends on the input is read once more,
# with its own name standing for "call me": the calls it makes say what
# loop it is.
#   no call               not a recursion: an If
#   every call is last    a loop that goes on while the test holds
#   one call, not last    two loops: down, keeping each argument; then back
#                         up through what the step does with the answer
#   anything else         refused (two calls: a tree), and said so
# A loop is `If{test, step, Same}` doubled K times (Code.bend): it stops at
# the first test that fails, and never runs more than 2^K rounds.
#
# Nothing here recurses without counting down: the reader is one machine
# (run) that takes a step at a time and is given a number of steps, so it
# always ends, with a program or a refusal.

# What a value is, while the program is read.
#   VZero, VPair       data known now (a pair's halves may be anything)
#   VE                 data known only when the program runs: a way into a
#                      variable (EVar, under ELeft and ERight)
#   VIf                one of two values, by a test not known now
#   VClo               a function
#   VChurch, VChurchF  $n, and $n given its function
#   VRecMk, VRec       {t, r, b} before and after its placeholder
#   VPend              a recursion that is to be a loop, short of arguments
#   VSelf              the recursion's own name, while its step is read
#   VRep               the placeholder a recursion site is given
type V is Data:
  VZero{}
  VPair{+a: V, +b: V}
  VE{+e: X.E}
  VIf{+c: X.E, +t: V, +e: V}
  VClo{+env: List<&2, V>, +body: T.T<Nat>}
  VChurch{+n: Nat}
  VChurchF{+n: Nat, +f: V}
  VRecMk{+rec: Rec}
  VRec{+rec: Rec}
  VPend{+rec: Rec, +need: Nat, +args: List<&2, V>}
  VSelf{+need: Nat, +args: List<&2, V>}
  VRep{}

type Rec is Data:
  Rec{+t: V, +r: V, +b: V}

# A binding written down: variable id is e.
type B is Data:
  B{+id: Nat, +e: X.E}

# The next unused variable, and the bindings of the block being written,
# newest first.
type St is Data:
  St{+next: Nat, +blk: List<&2, B>}

# A loop being read: its recursion, how many arguments it takes beyond the
# first, its state variable, where it starts, and the block it is in.
type Lp is Data:
  Lp{+rec: Rec, +m: Nat, +s: Nat, +init: X.E, +outer: List<&2, B>}

type Job is Data:
  JEval{+env: List<&2, V>, +t: T.T<Nat>}
  JApp{+f: V, +a: V}
  JApps{+f: V, +xs: List<&2, V>}

# What is left to do once a value is in hand.
type K is Data:
  KPairB{+env: List<&2, V>, +b: T.T<Nat>}
  KPairE{+a: V}
  KAppA{+env: List<&2, V>, +x: T.T<Nat>}
  KAppE{+f: V}
  KLeft{}
  KRight{}
  KIf{+env: List<&2, V>, +t: T.T<Nat>, +e: T.T<Nat>}
  KRecT{+env: List<&2, V>, +r: T.T<Nat>, +b: T.T<Nat>}
  KRecR{+vt: V, +env: List<&2, V>, +b: T.T<Nat>}
  KRecB{+vt: V, +vr: V}
  KArgs{+xs: List<&2, V>}
  KIter{+n: Nat, +f: V}
  KBrT{+c: X.E, +je: Job, +outer: List<&2, B>}
  KBrE{+c: X.E, +vt: V, +bt: List<&2, B>, +outer: List<&2, B>}
  KTest{+rec: Rec, +x: V, +outer: List<&2, B>}
  KProbe{+rec: Rec, +x: V, +outer: List<&2, B>, +m: Nat}
  KLoopT{+lp: Lp}
  KLoopR{+lp: Lp, +test: X.E}
  KLoopB{+lp: Lp, +test: X.E, +step: X.E}
  KChkV{+env: List<&2, V>, +tc: T.T<Nat>, +o: L.Origin}
  KChkF{+v: V, +o: L.Origin}
  KChk{+v: V, +o: L.Origin}
  KMain{+loops: Bool}
  KFinal{+loops: Bool}

type M is Data:
  MRun{+job: Job, +ks: List<&2, K>, +st: St}
  MRet{+v: V, +ks: List<&2, K>, +st: St}
  MDone{+e: X.E}
  MFail{+why: String}

# Values
# ------

# Data through and through (known now or not): what an expression can say.
def data.like(v: V) -> Bool:
  match v:
    case VZero{}:
      True{}
    case VPair{a, b}:
      data.like(a) && data.like(b)
    case VE{e}:
      True{}
    case VIf{c, t, e}:
      data.like(t) && data.like(e)
    case _:
      False{}

def all.data(vs: List<&2, V>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{v, rest}:
      data.like(v) && all.data(rest)

# Something that waits for an argument.
def fun.like(v: V) -> Bool:
  match v:
    case VClo{env, body}:
      True{}
    case VChurch{n}:
      True{}
    case VChurchF{n, f}:
      True{}
    case VRecMk{rec}:
      True{}
    case VRec{rec}:
      True{}
    case VPend{rec, need, args}:
      True{}
    case VSelf{need, args}:
      True{}
    case VIf{c, t, e}:
      fun.like(t) || fun.like(e)
    case _:
      False{}

# A data-like value as an expression.
def reify(v: V) -> X.E:
  match v:
    case VZero{}:
      X.EZero{}
    case VPair{a, b}:
      X.EPair{reify(a), reify(b)}
    case VE{e}:
      e
    case VIf{c, t, e}:
      X.EIf{c, reify(t), reify(e)}
    case _:
      X.EZero{}

# (x, (a1, (..., 0))) for a recursion of more than one argument; x alone
# for one.
def pack.list(vs: List<&2, V>) -> X.E:
  match vs:
    case Nil{}:
      X.EZero{}
    case Con{v, rest}:
      X.EPair{reify(v), pack.list(rest)}

def pack(m: Nat, vs: List<&2, V>) -> X.E:
  match m:
    case 0n:
      match vs:
        case Nil{}:
          X.EZero{}
        case Con{v, rest}:
          reify(v)
    case 1n+k:
      pack.list(vs)

def rights(n: Nat, e: X.E) -> X.E:
  match n:
    case 0n:
      e
    case 1n+k:
      X.ERight{rights(k, e)}

# The ways into a packed state: its j-th part, for j from `from` on, `left`
# more of them.
def parts.from(left: Nat, +s: Nat, +from: Nat) -> List<&2, V>:
  match left:
    case 0n:
      []
    case 1n+k:
      VE{X.ELeft{rights(from, X.EVar{s})}} <> parts.from(k, s, 1n+from)

def parts(m: Nat, +s: Nat) -> List<&2, V>:
  match m:
    case 0n:
      [VE{X.EVar{s}}]
    case 1n+k:
      parts.from(1n+1n+k, s, 0n)

def first.part(m: Nat, +s: Nat) -> V:
  match m:
    case 0n:
      VE{X.EVar{s}}
    case 1n+k:
      VE{X.ELeft{X.EVar{s}}}

def proj.if(c: X.E, t: Maybe<&2, V>, e: Maybe<&2, V>) -> Maybe<&2, V>:
  match t:
    case Some{x}:
      match e:
        case Some{y}:
          Some{VIf{c, x, y}}
        case None{}:
          None{}
    case None{}:
      None{}

# A half of a value, where it has one.
def proj(+left: Bool, v: V) -> Maybe<&2, V>:
  match v:
    case VZero{}:
      Some{VZero{}}
    case VPair{a, b}:
      Some{Bool.pick(V, left, a, b)}
    case VE{+e}:
      Some{VE{Bool.pick(X.E, left, X.ELeft{e}, X.ERight{e})}}
    case VIf{c, t, e}:
      proj.if(c, proj(left, t), proj(left, e))
    case _:
      None{}

def nth(env: List<&2, V>, n: Nat) -> Maybe<&2, V>:
  match env:
    case Nil{}:
      None{}
    case Con{v, rest}:
      match n:
        case 0n:
          Some{v}
        case 1n+k:
          nth(rest, k)

# A block around what it answers: each binding a Let, the oldest outermost.
def close(blk: List<&2, B>, e: X.E) -> X.E:
  match blk:
    case Nil{}:
      e
    case Con{b, rest}:
      match b:
        case B{id, x}:
          close(rest, X.mk.let(id, x, e))

# The machine
# -----------

def found(m: Maybe<&2, V>, ks: List<&2, K>, st: St) -> M:
  match m:
    case Some{v}:
      MRet{v, ks, st}
    case None{}:
      MFail{"a variable with no binder (the front end's term is not closed)"}

def eval(t: T.T<Nat>, +env: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match t:
    case T.TZero{loc}:
      MRet{VZero{}, ks, st}
    case T.TPair{loc, a, b}:
      MRun{JEval{env, a}, KPairB{env, b} <> ks, st}
    case T.TVar{loc, v}:
      found(nth(env, v), ks, st)
    case T.TApp{loc, f, x}:
      MRun{JEval{env, f}, KAppA{env, x} <> ks, st}
    case T.TLam{loc, k, name, body}:
      MRet{VClo{env, body}, ks, st}
    case T.TCheck{loc, kind, tc, c}:
      MRun{JEval{env, c}, KChkV{env, tc, L.Origin{kind, loc}} <> ks, st}
    case T.TIte{loc, i, th, e}:
      MRun{JEval{env, i}, KIf{env, th, e} <> ks, st}
    case T.TLeft{loc, x}:
      MRun{JEval{env, x}, KLeft{} <> ks, st}
    case T.TRight{loc, x}:
      MRun{JEval{env, x}, KRight{} <> ks, st}
    case T.TChurch{loc, n}:
      MRet{VChurch{U32.to_nat(n)}, ks, st}
    case T.TRec{loc, a, b, c}:
      MRun{JEval{env, a}, KRecT{env, b, c} <> ks, st}
    case T.TRep{loc}:
      MRet{VRep{}, ks, st}

# $n's function applied n times.
def iter(n: Nat, +f: V, x: V, ks: List<&2, K>, st: St) -> M:
  match n:
    case 0n:
      MRet{x, ks, st}
    case 1n+p:
      MRun{JApp{f, x}, KIter{p, f} <> ks, st}

# Two ways to go on, by a test not known now: each is read into a block of
# its own (the else after the then).
def branch(c: X.E, jt: Job, je: Job, ks: List<&2, K>, st: St) -> M:
  match st:
    case St{next, blk}:
      MRun{jt, KBrT{c, je, blk} <> ks, St{next, []}}

# The test of a recursion, on its argument, in a block of its own: where
# the test is not known now the block is dropped.
def rec.test(+rec: Rec, +x: V, ks: List<&2, K>, st: St) -> M:
  match rec:
    case Rec{t, r, b}:
      match st:
        case St{next, blk}:
          MRun{JApp{t, x}, KTest{rec, x, blk} <> ks, St{next, []}}

def rec.r(rec: Rec) -> V:
  match rec:
    case Rec{t, r, b}:
      r

def rec.b(rec: Rec) -> V:
  match rec:
    case Rec{t, r, b}:
      b

def rec.t(rec: Rec) -> V:
  match rec:
    case Rec{t, r, b}:
      t

# A recursion that is to be a loop has all its arguments (in order): the
# loop is read, its test first.
def loop.go(ok: Bool, +rec: Rec, +m: Nat, args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a function is handed round a recursion whose test depends on the input: the floor has no functions as values"}
    case True{}:
      match st:
        case St{+next, blk}:
          MRun{JApp{rec.t(rec), first.part(m, next)}, KLoopT{Lp{rec, m, next, pack(m, args), blk}} <> ks, St{1n+next, []}}

def loop.begin(+rec: Rec, +m: Nat, +args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  loop.go(all.data(args), rec, m, args, ks, st)

def pend(+rec: Rec, need: Nat, +args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match need:
    case 0n:
      MFail{"a recursion given more arguments than it takes"}
    case 1n+0n:
      loop.begin(rec, Nat.sub(List.length(&2, V, args), 1n), List.reverse(&2, V, args), ks, st)
    case 1n+1n+k:
      MRet{VPend{rec, 1n+k, args}, ks, st}

# The recursion's own name, given its last argument: a call, written down.
def self.go(ok: Bool, +m: Nat, args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a recursion calls itself with a function for an argument: the floor has no functions as values"}
    case True{}:
      match st:
        case St{+next, blk}:
          MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, X.ECall{pack(m, args)}} <> blk}}

def self(need: Nat, +args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match need:
    case 0n:
      MFail{"a recursion calls itself with more arguments than it takes"}
    case 1n+0n:
      self.go(all.data(args), Nat.sub(List.length(&2, V, args), 1n), List.reverse(&2, V, args), ks, st)
    case 1n+1n+k:
      MRet{VSelf{1n+k, args}, ks, st}

def apply(f: V, +a: V, ks: List<&2, K>, st: St) -> M:
  match f:
    case VClo{env, body}:
      MRun{JEval{a <> env, body}, ks, st}
    case VIf{c, ft, fe}:
      branch(c, JApp{ft, a}, JApp{fe, a}, ks, st)
    case VChurch{n}:
      MRet{VChurchF{n, a}, ks, st}
    case VChurchF{n, g}:
      iter(n, g, a, ks, st)
    case VRecMk{rec}:
      MRet{VRec{rec}, ks, st}
    case VRec{rec}:
      rec.test(rec, a, ks, st)
    case VPend{rec, need, args}:
      pend(rec, need, a <> args, ks, st)
    case VSelf{need, args}:
      self(need, a <> args, ks, st)
    case VRep{}:
      MFail{"a recursion's placeholder is applied"}
    case _:
      MFail{"data is applied as if it were a function"}

def start(job: Job, ks: List<&2, K>, st: St) -> M:
  match job:
    case JEval{env, t}:
      eval(t, env, ks, st)
    case JApp{f, a}:
      apply(f, a, ks, st)
    case JApps{f, xs}:
      match xs:
        case Nil{}:
          MRet{f, ks, st}
        case Con{x, rest}:
          apply(f, x, KArgs{rest} <> ks, st)

def projected(m: Maybe<&2, V>, ks: List<&2, K>, st: St) -> M:
  match m:
    case Some{v}:
      MRet{v, ks, st}
    case None{}:
      MFail{"left or right of a function"}

# A new variable for e, in the block being written.
def emit(e: X.E, ks: List<&2, K>, st: St) -> M:
  match st:
    case St{+next, blk}:
      MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, e} <> blk}}

# What a failed check says failed: the value, or 0 for a function.
def said(ok: Bool, v: V) -> X.E:
  match ok:
    case True{}:
      reify(v)
    case False{}:
      X.EZero{}

# A check's binding: nothing reads its variable, it is there to end the run.
def emit.chk(e: X.E, v: V, ks: List<&2, K>, st: St) -> M:
  match st:
    case St{+next, blk}:
      MRet{v, ks, St{1n+next, B{next, e} <> blk}}

def chk.if(ok: Bool, r: V, +v: V, +o: L.Origin, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a refinement check answers a function"}
    case True{}:
      emit.chk(X.EIf{reify(r), X.EZero{}, X.EAbort{o, said(data.like(v), v)}}, v, ks, st)

# A check's test has answered r for the value v: v where r is a pair; the
# end of the run where it is 0 (now, or when the program runs).
def checked(r: V, +v: V, +o: L.Origin, ks: List<&2, K>, st: St) -> M:
  match r:
    case VZero{}:
      emit.chk(X.EAbort{o, said(data.like(v), v)}, v, ks, st)
    case VPair{a, b}:
      MRet{v, ks, st}
    case VE{e}:
      emit.chk(X.EIf{e, X.EZero{}, X.EAbort{o, said(data.like(v), v)}}, v, ks, st)
    case VIf{+c, +t, +e}:
      chk.if(data.like(t) && data.like(e), VIf{c, t, e}, v, o, ks, st)
    case _:
      MFail{"a refinement check answers a function"}

def cond.if(ok: Bool, +c: X.E, t: V, e: V, jt: Job, je: Job, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"an if on a function"}
    case True{}:
      match st:
        case St{+next, blk}:
          branch(X.EVar{next}, jt, je, ks, St{1n+next, B{next, X.EIf{c, reify(t), reify(e)}} <> blk})

# if v then jt else je
def cond(v: V, jt: Job, je: Job, ks: List<&2, K>, st: St) -> M:
  match v:
    case VZero{}:
      MRun{je, ks, st}
    case VPair{a, b}:
      MRun{jt, ks, st}
    case VE{e}:
      branch(e, jt, je, ks, st)
    case VIf{c, +t, +e}:
      cond.if(data.like(t) && data.like(e), c, t, e, jt, je, ks, st)
    case _:
      MFail{"an if on a function"}

def only.if(may: Bool, then: Bool, c: X.E, e: X.E) -> X.E:
  match may:
    case False{}:
      e
    case True{}:
      match then:
        case True{}:
          X.EIf{c, e, X.EZero{}}
        case False{}:
          X.EIf{c, X.EZero{}, e}

# A branch's block, to be written outside its If: a binding that may end
# the run does so only where its branch is the one taken.
def hoist(blk: List<&2, B>, +then: Bool, +c: X.E) -> List<&2, B>:
  match blk:
    case Nil{}:
      []
    case Con{b, rest}:
      match b:
        case B{id, +e}:
          B{id, only.if(X.ab(e), then, c, e)} <> hoist(rest, then, c)

# Both ways read: one If where both answer data; else the two blocks go
# into the one being written (what they compute is computed either way,
# which changes no answer: but for a check, which stays under its test),
# and the value is one of two.
def merge(data: Bool, +c: X.E, +vt: V, +ve: V, +bt: List<&2, B>, +be: List<&2, B>, +outer: List<&2, B>, +next: Nat, ks: List<&2, K>) -> M:
  match data:
    case True{}:
      MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, X.EIf{c, close(bt, reify(vt)), close(be, reify(ve))}} <> outer}}
    case False{}:
      MRet{VIf{c, vt, ve}, ks, St{next, List.append(&2, B, hoist(be, False{}, c), List.append(&2, B, hoist(bt, True{}, c), outer))}}

# The bottom of what is left to do says how the program is being read:
# with long counted recursions as loops, or with every one written out.
def loops.on(ks: List<&2, K>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, rest}:
      match k:
        case KMain{g}:
          g
        case KFinal{g}:
          g
        case _:
          loops.on(rest)

def is.zero(v: V) -> Bool:
  match v:
    case VZero{}:
      True{}
    case _:
      False{}

def is.num(v: V) -> Bool:
  match v:
    case VZero{}:
      True{}
    case VPair{a, b}:
      is.zero(b) && is.num(a)
    case _:
      False{}

# A number known now, and at least n.
def big(n: Nat, v: V) -> Bool:
  match n:
    case 0n:
      is.num(v)
    case 1n+k:
      match v:
        case VPair{a, b}:
          is.zero(b) && big(k, a)
        case _:
          False{}

# A recursion's test holds, now. It is written out one more round; but
# one that counts down a number known now, of 16 or more, is read as a
# loop over that number instead (the number is forgotten, on purpose):
# written out, `Num 255` is 255 tests deep at every place it is checked.
def held(long: Bool, +rec: Rec, +x: V, +bt: List<&2, B>, +outer: List<&2, B>, +next: Nat, ks: List<&2, K>) -> M:
  match long:
    case False{}:
      MRun{JApps{rec.r(rec), [VRec{rec}, x]}, ks, St{next, List.append(&2, B, bt, outer)}}
    case True{}:
      MRun{JApp{rec.b(rec), VE{X.EVar{1n+next}}}, KProbe{rec, VE{X.EVar{next}}, B{next, reify(x)} <> outer, 0n} <> ks, St{1n+1n+next, []}}

def tested(st: St, tv: V, +rec: Rec, +x: V, +outer: List<&2, B>, +ks: List<&2, K>) -> M:
  match st:
    case St{+next, +bt}:
      match tv:
        case VZero{}:
          MRun{JApp{rec.b(rec), x}, ks, St{next, List.append(&2, B, bt, outer)}}
        case VPair{a, b}:
          held(big(16n, x) && loops.on(ks), rec, x, bt, outer, next, ks)
        case VE{e}:
          MRun{JApp{rec.b(rec), VE{X.EVar{next}}}, KProbe{rec, x, outer, 0n} <> ks, St{1n+next, []}}
        case VIf{c, t, e}:
          MRun{JApp{rec.b(rec), VE{X.EVar{next}}}, KProbe{rec, x, outer, 0n} <> ks, St{1n+next, []}}
        case _:
          MFail{"a recursion's test answers a function"}

# How many more arguments a recursion takes: its base, given a first, is
# given more while it answers a function.
def probe.more(ok: Bool, bv: V, +rec: Rec, +x: V, +outer: List<&2, B>, +m: Nat, +next: Nat, ks: List<&2, K>) -> M:
  match ok:
    case False{}:
      MFail{"a recursion whose base answers a function of more than eight arguments"}
    case True{}:
      MRun{JApp{bv, VE{X.EVar{next}}}, KProbe{rec, x, outer, 1n+m} <> ks, St{1n+next, []}}

def probe.done(m: Nat, +rec: Rec, +x: V, ks: List<&2, K>, st: St) -> M:
  match m:
    case 0n:
      loop.begin(rec, 0n, [x], ks, st)
    case 1n+k:
      MRet{VPend{rec, 1n+k, [x]}, ks, st}

def probed(st: St, fun: Bool, +bv: V, +rec: Rec, +x: V, +outer: List<&2, B>, +m: Nat, ks: List<&2, K>) -> M:
  match st:
    case St{+next, blk}:
      match fun:
        case True{}:
          probe.more(Nat.is_lt(m, 8n), bv, rec, x, outer, m, next, ks)
        case False{}:
          probe.done(m, rec, x, ks, St{next, outer})

def loop.tested(ok: Bool, +tv: V, +lp: Lp, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a recursion's test answers a function"}
    case True{}:
      match lp:
        case Lp{+rec, +m, +s, init, outer}:
          match st:
            case St{next, blk}:
              MRun{JApps{rec.r(rec), VSelf{1n+m, []} <> parts(m, s)}, KLoopR{lp, close(blk, reify(tv))} <> ks, St{next, []}}

def loop.stepped(ok: Bool, +rv: V, +lp: Lp, test: X.E, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a recursion whose test depends on the input answers a function (or a pair holding one): the floor has no functions as values"}
    case True{}:
      match lp:
        case Lp{+rec, +m, +s, init, outer}:
          match st:
            case St{next, blk}:
              MRun{JApps{rec.b(rec), parts(m, s)}, KLoopB{lp, test, close(blk, reify(rv))} <> ks, St{next, []}}

def loop.built(r: X.Built, outer: List<&2, B>, ks: List<&2, K>) -> M:
  match r:
    case X.Refused{why}:
      MFail{why}
    case X.Built{e, +next}:
      MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, e} <> outer}}

def loop.based(ok: Bool, +bv: V, lp: Lp, test: X.E, step: X.E, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a recursion whose test depends on the input answers a function at its base: the floor has no functions as values"}
    case True{}:
      match lp:
        case Lp{rec, m, s, init, outer}:
          match st:
            case St{next, blk}:
              loop.built(X.build(s, init, test, step, close(blk, reify(bv)), next), outer, ks)

def final(ok: Bool, +v: V, st: St) -> M:
  match ok:
    case False{}:
      MFail{"main answers a function, not data"}
    case True{}:
      match st:
        case St{next, blk}:
          MDone{close(blk, reify(v))}

def ret(+v: V, ks: List<&2, K>, st: St) -> M:
  match ks:
    case Nil{}:
      MFail{"nothing is left to do with a value"}
    case Con{k, rest}:
      match k:
        case KPairB{env, b}:
          MRun{JEval{env, b}, KPairE{v} <> rest, st}
        case KPairE{a}:
          MRet{VPair{a, v}, rest, st}
        case KAppA{env, x}:
          MRun{JEval{env, x}, KAppE{v} <> rest, st}
        case KAppE{f}:
          apply(f, v, rest, st)
        case KLeft{}:
          projected(proj(True{}, v), rest, st)
        case KRight{}:
          projected(proj(False{}, v), rest, st)
        case KIf{+env, t, e}:
          cond(v, JEval{env, t}, JEval{env, e}, rest, st)
        case KRecT{+env, r, b}:
          MRun{JEval{env, r}, KRecR{v, env, b} <> rest, st}
        case KRecR{vt, env, b}:
          MRun{JEval{env, b}, KRecB{vt, v} <> rest, st}
        case KRecB{vt, vr}:
          MRet{VRecMk{Rec{vt, vr, v}}, rest, st}
        case KArgs{xs}:
          MRun{JApps{v, xs}, rest, st}
        case KIter{n, f}:
          iter(n, f, v, rest, st)
        case KBrT{c, je, outer}:
          match st:
            case St{next, bt}:
              MRun{je, KBrE{c, v, bt, outer} <> rest, St{next, []}}
        case KBrE{c, +vt, bt, outer}:
          match st:
            case St{next, be}:
              merge(data.like(vt) && data.like(v), c, vt, v, bt, be, outer, next, rest)
        case KTest{rec, x, outer}:
          tested(st, v, rec, x, outer, rest)
        case KProbe{rec, x, outer, m}:
          probed(st, fun.like(v), v, rec, x, outer, m, rest)
        case KLoopT{lp}:
          loop.tested(data.like(v), v, lp, rest, st)
        case KLoopR{lp, test}:
          loop.stepped(data.like(v), v, lp, test, rest, st)
        case KLoopB{lp, test, step}:
          loop.based(data.like(v), v, lp, test, step, rest, st)
        case KChkV{env, tc, o}:
          MRun{JEval{env, tc}, KChkF{v, o} <> rest, st}
        case KChkF{cv, o}:
          apply(v, cv, KChk{cv, o} <> rest, st)
        case KChk{cv, o}:
          checked(v, cv, o, rest, st)
        case KMain{g}:
          apply(v, VE{X.EVar{0n}}, [KFinal{g}], st)
        case KFinal{g}:
          final(data.like(v), v, st)

def run(fuel: Nat, m: M) -> M:
  match fuel:
    case 0n:
      match m:
        case MDone{e}:
          MDone{e}
        case MFail{why}:
          MFail{why}
        case _:
          MFail{"reading the program takes more steps than closer is given (a recursion on what is known that does not end soon enough?)"}
    case 1n+f:
      match m:
        case MRun{job, ks, st}:
          run(f, start(job, ks, st))
        case MRet{v, ks, st}:
          run(f, ret(v, ks, st))
        case MDone{e}:
          MDone{e}
        case MFail{why}:
          MFail{why}

def answer(m: M) -> Result<&2, &2, String, X.E>:
  match m:
    case MDone{e}:
      Done{e}
    case MFail{why}:
      Fail{why}
    case _:
      Fail{"the reader stopped half way"}

def read(+loops: Bool, t: T.T<Nat>) -> M:
  run(U32.to_nat(2000000000), MRun{JEval{[], t}, [KMain{loops}], St{1n, []}})

# Read with long counted recursions as loops; where that is refused (such
# a recursion hands functions round), with every one written out.
def again(m: M, t: T.T<Nat>) -> Result<&2, &2, String, X.E>:
  match m:
    case MDone{e}:
      Done{e}
    case _:
      answer(read(False{}, t))

# main's term as an expression over variable 0, main's input; or why not.
def expr(+t: T.T<Nat>) -> Result<&2, &2, String, X.E>:
  again(read(True{}, t), t)
