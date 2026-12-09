import Base
import ./tel/Loc.bend as L
import ./tel/Term.bend as T
import ./Expr.bend as X

# From regular Telomare's lambda term (T.Term2, what the `bend` branch's
# own front end hands over) to a first-order program (Expr.bend), which
# Code.bend turns into the floor.
#
# The floor has no functions as values, so every function is used up here,
# while the program is read: this is a partial evaluator. It runs the term
# with what is known before any input (functions, pairs, numbers, texts),
# and writes down, over the input, only what depends on it. What it meets
# on the way:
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
# Code is shared through functions (Expr.bend's Fn, the floor's call). A
# function of the program, one that captures nothing but what is known,
# given all its arguments with some of them data not known now, is read
# once for that kind of call: with a parameter for each such datum, the
# other arguments as they are. If what it reads to is data and is big
# enough, it is a function of the program read, and this call and every
# later one of the same kind is a call of it. If not (it is small, or it
# answers a function, or reading it that way fails), the call is read in
# place, as every call was before.
#
# A recursion {t, r, b} whose test depends on the input is read once more,
# with its own name standing for "call me": the calls it makes say what
# loop it is.
#   no call               not a recursion: an If
#   every call is last    a loop that goes on while the test holds
#   one call, not last    two loops: down, keeping each argument; then back
#                         up through what the step does with the answer
#   anything else         refused (two calls: a tree), and said so
#
# Nothing here recurses without counting down: the reader is one machine
# (run) that takes a step at a time and is given a number of steps, so it
# always ends, with a program or a refusal.

# What is in scope: the values, the newest first, and whether all of them
# are known now and capture nothing that is not.
type Env is Data:
  Env{+ok: Bool, +vs: List<&2, V>}

# What a value is, while the program is read.
#   VZero, VPair       data known now (a pair's halves may be anything)
#   VE                 data known only when the program runs: a way into a
#                      variable (EVar, under ELeft and ERight)
#   VIf                one of two values, by a test not known now
#   VClo               a function: its own stamp; the stamp of the function
#                      of the program it is, given n arguments so far;
#                      whether that one captured only what is known (rok),
#                      and whether this one does (ok)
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
  VClo{+uid: Nat, +root: Nat, +rok: Bool, +ok: Bool, +n: Nat, +env: Env, +body: T.T<Nat>}
  VChurch{+n: Nat}
  VChurchF{+n: Nat, +f: V}
  VRecMk{+rec: Rec}
  VRec{+rec: Rec}
  VPend{+rec: Rec, +need: Nat, +args: List<&2, V>}
  VSelf{+need: Nat, +args: List<&2, V>}
  VRep{}

type Rec is Data:
  Rec{+id: Nat, +ok: Bool, +t: V, +r: V, +b: V}

# A binding written down: variable id is e.
type B is Data:
  B{+id: Nat, +e: X.E}

# What an argument is, for telling two calls of a function apart: data not
# known now (a parameter); data known now; a function that captures only
# what is known, by its stamp; $n; such a recursion.
type Sk is Data:
  SD{}
  SV{+v: V}
  SC{+uid: Nat}
  SN{+n: Nat}
  SR{+id: Nat}

type Kd is Data:
  Kd{+root: Nat, +args: List<&2, Sk>}

# What a kind of call was found to be: read in place (or being read now),
# or function fn of the program.
type Memo is Data:
  MIn{+key: Kd}
  MFn{+key: Kd, +fn: Nat}

# What is kept whatever else is undone: the kinds of call met, the
# functions made (the newest first; nf of them), where the run can end
# (ns of them), and how this reading goes: with functions (res), and with
# long counted recursions as loops (loops).
type G is Data:
  G{+memo: List<&2, Memo>, +fns: List<&2, X.Fn>, +nf: Nat, +sites: List<&2, L.Origin>, +res: Bool, +loops: Bool}

# The next unused variable (and stamp), and the bindings of the block
# being written, newest first.
type St is Data:
  St{+next: Nat, +blk: List<&2, B>, +g: G}

# A loop being read: its recursion, how many arguments it takes beyond the
# first, its state variable, where it starts, and the block it is in.
type Lp is Data:
  Lp{+rec: Rec, +m: Nat, +s: Nat, +init: X.E, +outer: List<&2, B>}

type Job is Data:
  JEval{+env: Env, +t: T.T<Nat>}
  JApp{+f: V, +a: V}
  JApps{+f: V, +xs: List<&2, V>}

# What is left to do once a value is in hand.
type K is Data:
  KPairB{+env: Env, +b: T.T<Nat>}
  KPairE{+a: V}
  KAppA{+env: Env, +x: T.T<Nat>}
  KAppE{+f: V}
  KLeft{}
  KRight{}
  KIf{+env: Env, +t: T.T<Nat>, +e: T.T<Nat>}
  KRecT{+env: Env, +r: T.T<Nat>, +b: T.T<Nat>}
  KRecR{+vt: V, +env: Env, +b: T.T<Nat>}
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
  KChkV{+env: Env, +tc: T.T<Nat>, +o: L.Origin}
  KChkF{+v: V, +o: L.Origin}
  KChk{+v: V, +o: L.Origin}
  KFun{+key: Kd, +pid: Nat, +outer: List<&2, B>, +alt: Job, +args: X.E}
  KMain{}
  KFinal{}

type M is Data:
  MRun{+job: Job, +ks: List<&2, K>, +st: St}
  MRet{+v: V, +ks: List<&2, K>, +st: St}
  MFail{+why: String, +ks: List<&2, K>, +st: St}
  MDone{+e: X.E, +g: G}
  MStop{+why: String}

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

def rec.ok(rec: Rec) -> Bool:
  match rec:
    case Rec{id, ok, t, r, b}:
      ok

def rec.id(rec: Rec) -> Nat:
  match rec:
    case Rec{id, ok, t, r, b}:
      id

def rec.r(rec: Rec) -> V:
  match rec:
    case Rec{id, ok, t, r, b}:
      r

def rec.b(rec: Rec) -> V:
  match rec:
    case Rec{id, ok, t, r, b}:
      b

def rec.t(rec: Rec) -> V:
  match rec:
    case Rec{id, ok, t, r, b}:
      t

# Known now, all of it, and capturing nothing that is not.
def sval(v: V) -> Bool:
  match v:
    case VZero{}:
      True{}
    case VPair{a, b}:
      sval(a) && sval(b)
    case VClo{uid, root, rok, ok, n, env, body}:
      ok
    case VChurch{n}:
      True{}
    case VChurchF{n, f}:
      sval(f)
    case VRecMk{rec}:
      rec.ok(rec)
    case VRec{rec}:
      rec.ok(rec)
    case VRep{}:
      True{}
    case _:
      False{}

# Something that waits for an argument.
def fun.like(v: V) -> Bool:
  match v:
    case VClo{uid, root, rok, ok, n, env, body}:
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

def look(env: Env, n: Nat) -> Maybe<&2, V>:
  match env:
    case Env{ok, vs}:
      nth(vs, n)

# The scope with one more value in front.
def push(+a: V, env: Env) -> Env:
  match env:
    case Env{ok, vs}:
      Env{ok && sval(a), a <> vs}

def env.ok(env: Env) -> Bool:
  match env:
    case Env{ok, vs}:
      ok

def env.vs(env: Env) -> List<&2, V>:
  match env:
    case Env{ok, vs}:
      vs

# A block around what it answers: each binding a Let, the oldest outermost.
def close(blk: List<&2, B>, e: X.E) -> X.E:
  match blk:
    case Nil{}:
      e
    case Con{b, rest}:
      match b:
        case B{id, x}:
          close(rest, X.mk.let(id, x, e))

# Kinds of call
# -------------

def veq(a: V, b: V) -> Bool:
  match a b:
    case VZero{} VZero{}:
      True{}
    case VPair{x, y} VPair{u, w}:
      veq(x, u) && veq(y, w)
    case _ _:
      False{}

def sk.eq(a: Sk, b: Sk) -> Bool:
  match a b:
    case SD{} SD{}:
      True{}
    case SV{x} SV{y}:
      veq(x, y)
    case SC{i} SC{j}:
      Nat.is_eq(i, j)
    case SN{i} SN{j}:
      Nat.is_eq(i, j)
    case SR{i} SR{j}:
      Nat.is_eq(i, j)
    case _ _:
      False{}

def sks.eq(a: List<&2, Sk>, b: List<&2, Sk>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      sk.eq(x, y) && sks.eq(xs, ys)
    case _ _:
      False{}

def key.eq(a: Kd, b: Kd) -> Bool:
  match a:
    case Kd{ra, sa}:
      match b:
        case Kd{rb, sb}:
          Nat.is_eq(ra, rb) && sks.eq(sa, sb)

# What an argument is; None where a call with it cannot be a function of
# the program (it is, or holds, a function that captures data not known).
def sk.data(like: Bool, known: Bool, v: V) -> Maybe<&2, Sk>:
  match like:
    case False{}:
      None{}
    case True{}:
      match known:
        case True{}:
          Some{SV{v}}
        case False{}:
          Some{SD{}}

def sk.fun(ok: Bool, s: Sk) -> Maybe<&2, Sk>:
  match ok:
    case True{}:
      Some{s}
    case False{}:
      None{}

def sk(+v: V) -> Maybe<&2, Sk>:
  match v:
    case VClo{uid, root, rok, ok, n, env, body}:
      sk.fun(ok, SC{uid})
    case VChurch{n}:
      Some{SN{n}}
    case VRec{rec}:
      sk.fun(rec.ok(rec), SR{rec.id(rec)})
    case VChurchF{n, f}:
      None{}
    case VRecMk{rec}:
      None{}
    case VPend{rec, need, args}:
      None{}
    case VSelf{need, args}:
      None{}
    case VRep{}:
      None{}
    case other:
      sk.data(data.like(other), sval(other), other)

def sk.cons(a: Maybe<&2, Sk>, rest: Maybe<&2, List<&2, Sk>>) -> Maybe<&2, List<&2, Sk>>:
  match a:
    case None{}:
      None{}
    case Some{x}:
      match rest:
        case None{}:
          None{}
        case Some{xs}:
          Some{x <> xs}

# What the first n values of a scope (a call's arguments, the last first)
# are.
def sks(n: Nat, vs: List<&2, V>) -> Maybe<&2, List<&2, Sk>>:
  match n:
    case 0n:
      Some{[]}
    case 1n+k:
      match vs:
        case Nil{}:
          None{}
        case Con{v, rest}:
          sk.cons(sk(v), sks(k, rest))

def any.dyn(s: List<&2, Sk>) -> Bool:
  match s:
    case Nil{}:
      False{}
    case Con{x, rest}:
      match x:
        case SD{}:
          True{}
        case _:
          any.dyn(rest)

# The scope a function is read in: each argument that is data not known
# now is a part of the parameter pid (the j-th such, from j on); the rest
# as it is.
def general(s: List<&2, Sk>, vs: List<&2, V>, +pid: Nat, +j: Nat) -> List<&2, V>:
  match s vs:
    case Con{SD{}, rest} Con{v, more}:
      VE{X.ELeft{rights(j, X.EVar{pid})}} <> general(rest, more, pid, 1n+j)
    case Con{x, rest} Con{v, more}:
      v <> general(rest, more, pid, j)
    case Nil{} vs:
      vs
    case Con{x, rest} Nil{}:
      []

# What a call hands the function: its arguments that are data not known
# now, packed in the same order.
def handed(s: List<&2, Sk>, vs: List<&2, V>) -> X.E:
  match s vs:
    case Con{SD{}, rest} Con{v, more}:
      X.EPair{reify(v), handed(rest, more)}
    case Con{x, rest} Con{v, more}:
      handed(rest, more)
    case _ _:
      X.EZero{}

type Hit is Data:
  HNone{}
  HIn{}
  HFn{+fn: Nat}

def memo.at(same: Bool, m: Memo, later: Hit) -> Hit:
  match same:
    case False{}:
      later
    case True{}:
      match m:
        case MIn{key}:
          HIn{}
        case MFn{key, fn}:
          HFn{fn}

def memo.key(m: Memo) -> Kd:
  match m:
    case MIn{key}:
      key
    case MFn{key, fn}:
      key

def memo.find(ms: List<&2, Memo>, +key: Kd) -> Hit:
  match ms:
    case Nil{}:
      HNone{}
    case Con{+m, rest}:
      memo.at(key.eq(memo.key(m), key), m, memo.find(rest, key))

# Does a term answer a function, as far as its text shows? (Then reading
# it as a function of the program would be thrown away.)
def tailfun(t: T.T<Nat>) -> Bool:
  match t:
    case T.TLam{loc, k, name, body}:
      True{}
    case T.TRec{loc, a, b, c}:
      True{}
    case T.TChurch{loc, n}:
      True{}
    case T.TApp{loc, f, x}:
      match f:
        case T.TLam{l2, k, name, body}:
          tailfun(body)
        case _:
          False{}
    case T.TIte{loc, i, th, e}:
      tailfun(th) || tailfun(e)
    case _:
      False{}

# The machine
# -----------

def found(m: Maybe<&2, V>, ks: List<&2, K>, st: St) -> M:
  match m:
    case Some{v}:
      MRet{v, ks, st}
    case None{}:
      MFail{"a variable with no binder (the front end's term is not closed)", ks, st}

def eval(t: T.T<Nat>, +env: Env, ks: List<&2, K>, st: St) -> M:
  match t:
    case T.TZero{loc}:
      MRet{VZero{}, ks, st}
    case T.TPair{loc, a, b}:
      MRun{JEval{env, a}, KPairB{env, b} <> ks, st}
    case T.TVar{loc, v}:
      found(look(env, v), ks, st)
    case T.TApp{loc, f, x}:
      MRun{JEval{env, f}, KAppA{env, x} <> ks, st}
    case T.TLam{loc, k, name, body}:
      match st:
        case St{+next, blk, g}:
          MRet{VClo{next, next, env.ok(env), env.ok(env), 0n, env, body}, ks, St{1n+next, blk, g}}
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
    case St{next, blk, g}:
      MRun{jt, KBrT{c, je, blk} <> ks, St{next, [], g}}

# The test of a recursion, on its argument, in a block of its own: where
# the test is not known now the block is dropped.
def rec.test(+rec: Rec, +x: V, ks: List<&2, K>, st: St) -> M:
  match st:
    case St{next, blk, g}:
      MRun{JApp{rec.t(rec), x}, KTest{rec, x, blk} <> ks, St{next, [], g}}

# A recursion that is to be a loop has all its arguments (in order): the
# loop is read, its test first.
def loop.go(ok: Bool, +rec: Rec, +m: Nat, args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a function is handed round a recursion whose test depends on the input: the floor has no functions as values", ks, st}
    case True{}:
      match st:
        case St{+next, blk, g}:
          MRun{JApp{rec.t(rec), first.part(m, next)}, KLoopT{Lp{rec, m, next, pack(m, args), blk}} <> ks, St{1n+next, [], g}}

def loop.begin(+rec: Rec, +m: Nat, +args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  loop.go(all.data(args), rec, m, args, ks, st)

def pend(+rec: Rec, need: Nat, +args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match need:
    case 0n:
      MFail{"a recursion given more arguments than it takes", ks, st}
    case 1n+0n:
      loop.begin(rec, Nat.sub(List.length(&2, V, args), 1n), List.reverse(&2, V, args), ks, st)
    case 1n+1n+k:
      MRet{VPend{rec, 1n+k, args}, ks, st}

# The recursion's own name, given its last argument: a call, written down.
def self.go(ok: Bool, +m: Nat, args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a recursion calls itself with a function for an argument: the floor has no functions as values", ks, st}
    case True{}:
      match st:
        case St{+next, blk, g}:
          MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, X.ECall{pack(m, args)}} <> blk, g}}

def self(need: Nat, +args: List<&2, V>, ks: List<&2, K>, st: St) -> M:
  match need:
    case 0n:
      MFail{"a recursion calls itself with more arguments than it takes", ks, st}
    case 1n+0n:
      self.go(all.data(args), Nat.sub(List.length(&2, V, args), 1n), List.reverse(&2, V, args), ks, st)
    case 1n+1n+k:
      MRet{VSelf{1n+k, args}, ks, st}

# A call of a function of the program, of a kind met before or not.
def spec.hit(h: Hit, +key: Kd, +s: List<&2, Sk>, +env: Env, +body: T.T<Nat>, ks: List<&2, K>, st: St) -> M:
  match h:
    case HIn{}:
      MRun{JEval{env, body}, ks, st}
    case HFn{fn}:
      match st:
        case St{+next, blk, g}:
          MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, X.EApp{fn, handed(s, env.vs(env))}} <> blk, g}}
    case HNone{}:
      match st:
        case St{+next, blk, g}:
          match g:
            case G{memo, fns, nf, sites, res, loops}:
              MRun{JEval{Env{False{}, general(s, env.vs(env), next, 0n)}, body},
                KFun{key, next, blk, JEval{env, body}, handed(s, env.vs(env))} <> ks,
                St{1n+next, [], G{MIn{key} <> memo, fns, nf, sites, res, loops}}}

def g.memo(g: G) -> List<&2, Memo>:
  match g:
    case G{memo, fns, nf, sites, res, loops}:
      memo

def g.res(g: G) -> Bool:
  match g:
    case G{memo, fns, nf, sites, res, loops}:
      res

def g.loops(g: G) -> Bool:
  match g:
    case G{memo, fns, nf, sites, res, loops}:
      loops

def st.g(st: St) -> G:
  match st:
    case St{next, blk, g}:
      g

def spec.dyn(dyn: Bool, +root: Nat, +s: List<&2, Sk>, +env: Env, +body: T.T<Nat>, ks: List<&2, K>, +st: St) -> M:
  match dyn:
    case False{}:
      MRun{JEval{env, body}, ks, st}
    case True{}:
      spec.hit(memo.find(g.memo(st.g(st)), Kd{root, s}), Kd{root, s}, s, env, body, ks, st)

def spec(m: Maybe<&2, List<&2, Sk>>, +root: Nat, +env: Env, +body: T.T<Nat>, ks: List<&2, K>, st: St) -> M:
  match m:
    case None{}:
      MRun{JEval{env, body}, ks, st}
    case Some{+s}:
      spec.dyn(any.dyn(s), root, s, env, body, ks, st)

# A function given its last argument: read as a function of the program
# where it may be (try), in place where not.
def sat(try: Bool, +root: Nat, +n: Nat, +env: Env, +body: T.T<Nat>, ks: List<&2, K>, st: St) -> M:
  match try:
    case False{}:
      MRun{JEval{env, body}, ks, st}
    case True{}:
      spec(sks(n, env.vs(env)), root, env, body, ks, st)

# A function given an argument: one more of several, or its last.
def clo(body: T.T<Nat>, +root: Nat, +rok: Bool, ok: Bool, +n: Nat, env: Env, +a: V, ks: List<&2, K>, +st: St) -> M:
  match body:
    case T.TLam{loc, k, name, inner}:
      match st:
        case St{+next, blk, g}:
          MRet{VClo{next, root, rok, ok && sval(a), 1n+n, push(a, env), inner}, ks, St{1n+next, blk, g}}
    case +other:
      sat(rok && g.res(st.g(st)) && Bool.not(tailfun(other)), root, 1n+n, push(a, env), other, ks, st)

def apply(f: V, +a: V, ks: List<&2, K>, st: St) -> M:
  match f:
    case VClo{uid, root, rok, ok, n, env, body}:
      clo(body, root, rok, ok, n, env, a, ks, st)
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
      MFail{"a recursion's placeholder is applied", ks, st}
    case _:
      MFail{"data is applied as if it were a function", ks, st}

# main, given its input: read in place.
def enter(f: V, +a: V, ks: List<&2, K>, st: St) -> M:
  match f:
    case VClo{uid, root, rok, ok, n, env, body}:
      MRun{JEval{push(a, env), body}, ks, st}
    case other:
      apply(other, a, ks, st)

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
      MFail{"left or right of a function", ks, st}

# What a failed check says failed: the value, or 0 for a function.
def said(ok: Bool, v: V) -> X.E:
  match ok:
    case True{}:
      reify(v)
    case False{}:
      X.EZero{}

# Where the run can end: an origin's number (from 1), a new one where it
# has none.
def site.at(sites: List<&2, L.Origin>, +key: String, +n: Nat) -> Maybe<&2, Nat>:
  match sites:
    case Nil{}:
      None{}
    case Con{o, rest}:
      Bool.pick(Maybe<&2, Nat>, String.eq(L.origin.key(o), key), Some{n}, site.at(rest, key, 1n+n))

type Sited is Data:
  Sited{+n: Nat, +g: G}

def site.new(m: Maybe<&2, Nat>, +o: L.Origin, g: G) -> Sited:
  match m:
    case Some{n}:
      Sited{n, g}
    case None{}:
      match g:
        case G{memo, fns, nf, +sites, res, loops}:
          Sited{1n+List.length(&2, L.Origin, sites), G{memo, fns, nf, List.append(&2, L.Origin, sites, [o]), res, loops}}

def g.sites(g: G) -> List<&2, L.Origin>:
  match g:
    case G{memo, fns, nf, sites, res, loops}:
      sites

def site(+o: L.Origin, +g: G) -> Sited:
  site.new(site.at(g.sites(g), L.origin.key(o), 1n), o, g)

# A check's binding: nothing reads its variable, it is there to end the
# run. e is the binding, given the number of where.
def emit.end(s: Sited, +what: X.E, +next: Nat, blk: List<&2, B>, v: V, ks: List<&2, K>) -> M:
  match s:
    case Sited{n, g}:
      MRet{v, ks, St{1n+next, B{next, X.EAbort{n, what}} <> blk, g}}

def emit.when(s: Sited, c: X.E, +what: X.E, +next: Nat, blk: List<&2, B>, v: V, ks: List<&2, K>) -> M:
  match s:
    case Sited{n, g}:
      MRet{v, ks, St{1n+next, B{next, X.EIf{c, X.EZero{}, X.EAbort{n, what}}} <> blk, g}}

def chk.if(ok: Bool, r: V, +v: V, +o: L.Origin, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a refinement check answers a function", ks, st}
    case True{}:
      match st:
        case St{next, blk, g}:
          emit.when(site(o, g), reify(r), said(data.like(v), v), next, blk, v, ks)

# A check's test has answered r for the value v: v where r is a pair; the
# end of the run where it is 0 (now, or when the program runs).
def checked(r: V, +v: V, +o: L.Origin, ks: List<&2, K>, st: St) -> M:
  match r:
    case VZero{}:
      match st:
        case St{next, blk, g}:
          emit.end(site(o, g), said(data.like(v), v), next, blk, v, ks)
    case VPair{a, b}:
      MRet{v, ks, st}
    case VE{e}:
      match st:
        case St{next, blk, g}:
          emit.when(site(o, g), e, said(data.like(v), v), next, blk, v, ks)
    case VIf{+c, +t, +e}:
      chk.if(data.like(t) && data.like(e), VIf{c, t, e}, v, o, ks, st)
    case _:
      MFail{"a refinement check answers a function", ks, st}

def cond.if(ok: Bool, +c: X.E, t: V, e: V, jt: Job, je: Job, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"an if on a function", ks, st}
    case True{}:
      match st:
        case St{+next, blk, g}:
          branch(X.EVar{next}, jt, je, ks, St{1n+next, B{next, X.EIf{c, reify(t), reify(e)}} <> blk, g})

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
      MFail{"an if on a function", ks, st}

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
# the run (or calls a function) does so only where its branch is the one
# taken.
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
def merge(data: Bool, +c: X.E, +vt: V, +ve: V, +bt: List<&2, B>, +be: List<&2, B>, +outer: List<&2, B>, +next: Nat, g: G, ks: List<&2, K>) -> M:
  match data:
    case True{}:
      MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, X.EIf{c, close(bt, reify(vt)), close(be, reify(ve))}} <> outer, g}}
    case False{}:
      MRet{VIf{c, vt, ve}, ks, St{next, List.append(&2, B, hoist(be, False{}, c), List.append(&2, B, hoist(bt, True{}, c), outer)), g}}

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
def held(long: Bool, +rec: Rec, +x: V, +bt: List<&2, B>, +outer: List<&2, B>, +next: Nat, g: G, ks: List<&2, K>) -> M:
  match long:
    case False{}:
      MRun{JApps{rec.r(rec), [VRec{rec}, x]}, ks, St{next, List.append(&2, B, bt, outer), g}}
    case True{}:
      MRun{JApp{rec.b(rec), VE{X.EVar{1n+next}}}, KProbe{rec, VE{X.EVar{next}}, B{next, reify(x)} <> outer, 0n} <> ks, St{1n+1n+next, [], g}}

def tested(st: St, tv: V, +rec: Rec, +x: V, +outer: List<&2, B>, ks: List<&2, K>) -> M:
  match st:
    case St{+next, +bt, +g}:
      match tv:
        case VZero{}:
          MRun{JApp{rec.b(rec), x}, ks, St{next, List.append(&2, B, bt, outer), g}}
        case VPair{a, b}:
          held(big(16n, x) && g.loops(g), rec, x, bt, outer, next, g, ks)
        case VE{e}:
          MRun{JApp{rec.b(rec), VE{X.EVar{next}}}, KProbe{rec, x, outer, 0n} <> ks, St{1n+next, [], g}}
        case VIf{c, t, e}:
          MRun{JApp{rec.b(rec), VE{X.EVar{next}}}, KProbe{rec, x, outer, 0n} <> ks, St{1n+next, [], g}}
        case _:
          MFail{"a recursion's test answers a function", ks, St{next, bt, g}}

# How many more arguments a recursion takes: its base, given a first, is
# given more while it answers a function.
def probe.more(ok: Bool, bv: V, +rec: Rec, +x: V, +outer: List<&2, B>, +m: Nat, +next: Nat, g: G, ks: List<&2, K>) -> M:
  match ok:
    case False{}:
      MFail{"a recursion whose base answers a function of more than eight arguments", ks, St{next, outer, g}}
    case True{}:
      MRun{JApp{bv, VE{X.EVar{next}}}, KProbe{rec, x, outer, 1n+m} <> ks, St{1n+next, [], g}}

def probe.done(m: Nat, +rec: Rec, +x: V, ks: List<&2, K>, st: St) -> M:
  match m:
    case 0n:
      loop.begin(rec, 0n, [x], ks, st)
    case 1n+k:
      MRet{VPend{rec, 1n+k, [x]}, ks, st}

def probed(st: St, fun: Bool, +bv: V, +rec: Rec, +x: V, +outer: List<&2, B>, +m: Nat, ks: List<&2, K>) -> M:
  match st:
    case St{+next, blk, g}:
      match fun:
        case True{}:
          probe.more(Nat.is_lt(m, 8n), bv, rec, x, outer, m, next, g, ks)
        case False{}:
          probe.done(m, rec, x, ks, St{next, outer, g})

def loop.tested(ok: Bool, +tv: V, +lp: Lp, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a recursion's test answers a function", ks, st}
    case True{}:
      match lp:
        case Lp{+rec, +m, +s, init, outer}:
          match st:
            case St{next, blk, g}:
              MRun{JApps{rec.r(rec), VSelf{1n+m, []} <> parts(m, s)}, KLoopR{lp, close(blk, reify(tv))} <> ks, St{next, [], g}}

def loop.stepped(ok: Bool, +rv: V, +lp: Lp, test: X.E, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a recursion whose test depends on the input answers a function (or a pair holding one): the floor has no functions as values", ks, st}
    case True{}:
      match lp:
        case Lp{+rec, +m, +s, init, outer}:
          match st:
            case St{next, blk, g}:
              MRun{JApps{rec.b(rec), parts(m, s)}, KLoopB{lp, test, close(blk, reify(rv))} <> ks, St{next, [], g}}

def loop.built(r: X.Built, +outer: List<&2, B>, +g: G, +old: Nat, ks: List<&2, K>) -> M:
  match r:
    case X.Refused{why}:
      MFail{why, ks, St{old, outer, g}}
    case X.Built{e, +next}:
      MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, e} <> outer, g}}

def loop.based(ok: Bool, +bv: V, lp: Lp, test: X.E, step: X.E, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      MFail{"a recursion whose test depends on the input answers a function at its base: the floor has no functions as values", ks, st}
    case True{}:
      match lp:
        case Lp{rec, m, s, init, outer}:
          match st:
            case St{+next, blk, g}:
              loop.built(X.build(s, init, test, step, close(blk, reify(bv)), next), outer, g, next, ks)

# A function of the program has been read, for one kind of call, to e: a
# function where e is big enough; else the call is read in place.
def fun.made(big: Bool, e: X.E, key: Kd, pid: Nat, outer: List<&2, B>, alt: Job, args: X.E, +next: Nat, g: G, ks: List<&2, K>) -> M:
  match big:
    case False{}:
      MRun{alt, ks, St{next, outer, g}}
    case True{}:
      match g:
        case G{memo, fns, +nf, sites, res, loops}:
          MRet{VE{X.EVar{next}}, ks, St{1n+next, B{next, X.EApp{nf, args}} <> outer,
            G{MFn{key, nf} <> memo, X.Fn{pid, e} <> fns, 1n+nf, sites, res, loops}}}

def fun.read(+e: X.E, key: Kd, pid: Nat, outer: List<&2, B>, alt: Job, args: X.E, next: Nat, g: G, ks: List<&2, K>) -> M:
  fun.made(X.big(e, 24n), e, key, pid, outer, alt, args, next, g, ks)

def fun.done(ok: Bool, v: V, key: Kd, pid: Nat, outer: List<&2, B>, alt: Job, args: X.E, ks: List<&2, K>, st: St) -> M:
  match ok:
    case False{}:
      match st:
        case St{next, blk, g}:
          MRun{alt, ks, St{next, outer, g}}
    case True{}:
      match st:
        case St{next, blk, g}:
          fun.read(X.pruned(close(blk, reify(v))), key, pid, outer, alt, args, next, g, ks)

def final(ok: Bool, +v: V, st: St) -> M:
  match ok:
    case False{}:
      MFail{"main answers a function, not data", [], st}
    case True{}:
      match st:
        case St{next, blk, g}:
          MDone{X.pruned(close(blk, reify(v))), g}

def ret(+v: V, ks: List<&2, K>, st: St) -> M:
  match ks:
    case Nil{}:
      MFail{"nothing is left to do with a value", [], st}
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
        case KRecB{+vt, +vr}:
          match st:
            case St{+next, blk, g}:
              MRet{VRecMk{Rec{next, sval(vt) && sval(vr) && sval(v), vt, vr, v}}, rest, St{1n+next, blk, g}}
        case KArgs{xs}:
          MRun{JApps{v, xs}, rest, st}
        case KIter{n, f}:
          iter(n, f, v, rest, st)
        case KBrT{c, je, outer}:
          match st:
            case St{next, bt, g}:
              MRun{je, KBrE{c, v, bt, outer} <> rest, St{next, [], g}}
        case KBrE{c, +vt, bt, outer}:
          match st:
            case St{next, be, g}:
              merge(data.like(vt) && data.like(v), c, vt, v, bt, be, outer, next, g, rest)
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
        case KFun{key, pid, outer, alt, args}:
          fun.done(data.like(v), v, key, pid, outer, alt, args, rest, st)
        case KMain{}:
          enter(v, VE{X.EVar{0n}}, [KFinal{}], st)
        case KFinal{}:
          final(data.like(v), v, st)

# Reading failed: back to the nearest function being read (its call is
# read in place instead), keeping what was learnt (g); where there is
# none, the program is refused.
def unwind(ks: List<&2, K>, why: String, +next: Nat, +g: G) -> M:
  match ks:
    case Nil{}:
      MStop{why}
    case Con{k, rest}:
      match k:
        case KFun{key, pid, outer, alt, args}:
          MRun{alt, rest, St{next, outer, g}}
        case _:
          unwind(rest, why, next, g)

def failed(why: String, ks: List<&2, K>, st: St) -> M:
  match st:
    case St{next, blk, g}:
      unwind(ks, why, next, g)

def run(fuel: Nat, m: M) -> M:
  match fuel:
    case 0n:
      match m:
        case MDone{e, g}:
          MDone{e, g}
        case MStop{why}:
          MStop{why}
        case MFail{why, ks, st}:
          MStop{why}
        case _:
          MStop{"reading the program takes more steps than closer is given (a recursion on what is known that does not end soon enough?)"}
    case 1n+f:
      match m:
        case MRun{job, ks, st}:
          run(f, start(job, ks, st))
        case MRet{v, ks, st}:
          run(f, ret(v, ks, st))
        case MFail{why, ks, st}:
          run(f, failed(why, ks, st))
        case MDone{e, g}:
          MDone{e, g}
        case MStop{why}:
          MStop{why}

# The functions made, each calling older ones counted back from itself:
# count is how many there are from this one down.
def fns.rel(fns: List<&2, X.Fn>, +count: Nat) -> List<&2, X.Fn>:
  match fns:
    case Nil{}:
      []
    case Con{fn, rest}:
      match fn:
        case X.Fn{par, body}:
          X.Fn{par, X.rel(body, Nat.sub(count, 1n))} <> fns.rel(rest, Nat.sub(count, 1n))

def prog(e: X.E, g: G) -> X.Prog:
  match g:
    case G{memo, fns, +nf, sites, res, loops}:
      X.Prog{fns.rel(fns, nf), X.rel(e, nf), sites}

def read(res: Bool, loops: Bool, t: T.T<Nat>) -> M:
  run(U32.to_nat(2000000000), MRun{JEval{Env{True{}, []}, t}, [KMain{}], St{1n, [], G{[], [], 0n, [], res, loops}}})

def why.of(m: M) -> String:
  match m:
    case MStop{why}:
      why
    case _:
      "the reader stopped half way"

# Read with long counted recursions written out, and no functions.
def third(m: M) -> Result<&2, &2, String, X.Prog>:
  match m:
    case MDone{e, g}:
      Done{prog(e, g)}
    case other:
      Fail{why.of(other)}

# Read with no functions of the program: every call in place.
def second(m: M, t: T.T<Nat>) -> Result<&2, &2, String, X.Prog>:
  match m:
    case MDone{e, g}:
      Done{prog(e, g)}
    case _:
      third(read(False{}, False{}, t))

def first(m: M, +t: T.T<Nat>) -> Result<&2, &2, String, X.Prog>:
  match m:
    case MDone{e, g}:
      Done{prog(e, g)}
    case _:
      second(read(False{}, True{}, t), t)

# main's term as a program over variable 0, main's input; or why not.
# Read with functions of the program and long counted recursions as
# loops; where that is refused, with every call in place; where that is,
# with every recursion on what is known written out too.
def expr(+t: T.T<Nat>) -> Result<&2, &2, String, X.Prog>:
  first(read(True{}, True{}, t), t)
