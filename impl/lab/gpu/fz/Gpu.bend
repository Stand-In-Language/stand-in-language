# The command's GPU: what `telomare gpu` runs (and `bench cl`).
#
# A program runs as T.pexec runs it (Telomare.bend), and where T.pexec
# would fork, the whole tree of forks below is handed to the GPU at once:
# its leaves are jobs, one GPU lane each, and their answers are put back
# together here. The GPU runs the same T.Code with an interpreter of T.exec
# (impl/gpu.c, OpenCL: the only code outside Bend the command uses). When
# the tree has few leaves, or there is no GPU, or a lane runs out of room,
# the tree runs on the cores (T.pexec) instead: the answer is the same.
#
# This file is not under the laws: T.gpu (Telomare.bend) is the law's GPU,
# pure Bend. This is how the command reaches a GPU that Bend's `!` cannot
# (Bend's `!` needs CUDA; see impl/GPU.md).

import Base
import ../../../../Spec.bend as S
import ../../../Telomare.bend as T

# A job: run code c on datum d, under condition k (as T.exec(c, d, k)).
type Job is Data:
  Job{+c: T.Code, +d: S.D, +k: Bool}

# The jobs' answers, in order, from the GPU; [] when it cannot.
def Gpu.run(jobs: List<&2, Job>) -> IO(List<&2, S.D>):
  import "./gpu.c"

# on the cores: T.pexec, with the code and plan read after it (so that
# T.pexec, and T.exec under it, only borrow them: see impl/NOTES.md)
def cpu(+f: T.Code, +m: T.Plan, +d: S.D, c: Bool) -> S.D:
  T.done2(T.done(T.pexec(f, m, d, c), f), m)

# A tree of forks: jobs at its leaves, and what is known without running.
type JT is Data:
  JLeaf{+j: Job}
  JPair{+a: JT, +b: JT}
  JLit{+d: S.D}

# The tree of forks below f, as T.pexec would walk it (m is f's plan).
def collect(+f: T.Code, +m: T.Plan, +d: S.D, c: Bool) -> JT:
  match f m:
    case T.On{p, x} T.PWalk1{a}:
      collect(x, a, T.get(p, d), False{})
    case T.Dup{p, q} T.PWalk2{a, b}:
      JPair{collect(p, a, d, False{}), collect(q, b, d, False{})}
    case T.Dup{p, q} T.PFork{a, b}:
      JPair{collect(p, a, d, False{}), collect(q, b, d, False{})}
    case T.Par{p, q} T.PWalk2{a, b}:
      match d:
        case S.Atom{}:
          JPair{collect(p, a, S.Atom{}, False{}), collect(q, b, S.Atom{}, False{})}
        case S.Pair{x, y}:
          JPair{collect(p, a, x, False{}), collect(q, b, y, False{})}
    case T.Par{p, q} T.PFork{a, b}:
      match d:
        case S.Atom{}:
          JPair{collect(p, a, S.Atom{}, False{}), collect(q, b, S.Atom{}, False{})}
        case S.Pair{x, y}:
          JPair{collect(p, a, x, False{}), collect(q, b, y, False{})}
    case T.Swp{p, q} T.PWalk2{a, b}:
      match d:
        case S.Atom{}:
          JPair{collect(p, a, S.Atom{}, False{}), collect(q, b, S.Atom{}, False{})}
        case S.Pair{x, y}:
          JPair{collect(p, a, y, False{}), collect(q, b, x, False{})}
    case T.Swp{p, q} T.PFork{a, b}:
      match d:
        case S.Atom{}:
          JPair{collect(p, a, S.Atom{}, False{}), collect(q, b, S.Atom{}, False{})}
        case S.Pair{x, y}:
          JPair{collect(p, a, y, False{}), collect(q, b, x, False{})}
    case T.KR{p} T.PWalk1{a}:
      JPair{collect(p, a, d, False{}), JLit{S.Atom{}}}
    case T.KL{q} T.PWalk1{a}:
      JPair{JLit{S.Atom{}}, collect(q, a, d, False{})}
    case T.Sel{t, b} T.PWalk1{a}:
      collect(b, a, d, T.isp(t, d))
    case T.Alt{p, q} T.PWalk2{a, b}:
      match c:
        case True{}:
          collect(p, a, d, False{})
        case False{}:
          collect(q, b, d, False{})
    case T.Opt{p} T.PWalk1{a}:
      match c:
        case True{}:
          collect(p, a, d, False{})
        case False{}:
          JLit{d}
    case T.Opn{q} T.PWalk1{a}:
      match c:
        case True{}:
          JLit{d}
        case False{}:
          collect(q, a, d, False{})
    case f m:
      JLeaf{Job{f, d, c}}

# the jobs, left to right
def flat(t: JT, acc: List<&2, Job>) -> List<&2, Job>:
  match t:
    case JLeaf{j}:
      j <> acc
    case JPair{a, b}:
      flat(a, flat(b, acc))
    case JLit{d}:
      acc

def width(t: JT, n: U32) -> U32:
  match t:
    case JLeaf{j}:
      (n + 1 : U32)
    case JPair{a, b}:
      width(a, width(b, n))
    case JLit{d}:
      n

def forms(t: JT) -> Nat:
  match t:
    case JLeaf{j}:
      1n
    case JPair{a, b}:
      1n+Nat.add(forms(a), forms(b))
    case JLit{d}:
      1n

# The answers put back: a walk of the tree, left to right, on a stack (W:
# a tree to walk, or B: make a pair of the last two answers).
type Wk is Data:
  W{+t: JT}
  B{}

def head(rs: List<&2, S.D>) -> S.D:
  match rs:
    case Nil{}:
      S.Atom{}
    case Con{r, t}:
      r

def tail(rs: List<&2, S.D>) -> List<&2, S.D>:
  match rs:
    case Nil{}:
      []
    case Con{r, t}:
      t

def pair2(vs: List<&2, S.D>) -> List<&2, S.D>:
  match vs:
    case Con{b, Con{a, r}}:
      S.Pair{a, b} <> r
    case vs:
      vs

def put(n: Nat, ws: List<&2, Wk>, +rs: List<&2, S.D>, vs: List<&2, S.D>) -> S.D:
  match n:
    case 0n:
      head(vs)
    case 1n+k:
      match ws:
        case Nil{}:
          head(vs)
        case Con{W{JLeaf{j}}, r}:
          put(k, r, tail(rs), head(rs) <> vs)
        case Con{W{JPair{a, b}}, r}:
          put(k, W{a} <> W{b} <> B{} <> r, rs, vs)
        case Con{W{JLit{d}}, r}:
          put(k, r, rs, d <> vs)
        case Con{B{}, r}:
          put(k, r, rs, pair2(vs))

def answer(rs: List<&2, S.D>, +t: JT, +f: T.Code, +m: T.Plan, +d: S.D, c: Bool) -> S.D:
  match rs:
    case Nil{}:
      cpu(f, m, d, c)
    case Con{r, more}:
      put(Nat.mul(3n, forms(t)), [W{t}], Con{r, more}, [])

# The work below a code, roughly: forms gone through, a loop counted at
# every round it may make, up to 2^30.
def cap(n: U32) -> U32:
  U32.min(1073741824, n)

def est(c: T.Code) -> U32:
  match c:
    case T.Zap{}:
      1
    case T.Get{p}:
      1
    case T.On{p, x}:
      cap((1 + est(x) : U32))
    case T.Seq{p, q}:
      cap((est(p) + est(q) : U32))
    case T.Dup{p, q}:
      cap((1 + est(p) + est(q) : U32))
    case T.Par{p, q}:
      cap((1 + est(p) + est(q) : U32))
    case T.Swp{p, q}:
      cap((1 + est(p) + est(q) : U32))
    case T.KR{p}:
      cap((1 + est(p) : U32))
    case T.KL{q}:
      cap((1 + est(q) : U32))
    case T.Sel{t, b}:
      cap((1 + est(b) : U32))
    case T.Tst{t, b}:
      cap((est(t) + est(b) : U32))
    case T.Alt{p, q}:
      cap((est(p) + est(q) : U32))
    case T.Opt{p}:
      cap((1 + est(p) : U32))
    case T.Opn{q}:
      cap((1 + est(q) : U32))
    case T.Rep{p}:
      cap((2 * est(p) : U32))
    case T.TwW{t, o}:
      cap((2 * est(o) : U32))
    case T.TwU{t, o}:
      cap((2 * est(o) : U32))
    case T.TwGW{t, o}:
      cap((2 * (est(t) + est(o)) : U32))
    case T.TwGU{t, o}:
      cap((2 * (est(t) + est(o)) : U32))

# the work of a tree's jobs, up to 2^30
def work(t: JT, n: U32) -> U32:
  match t:
    case JLeaf{Job{c, d, k}}:
      cap((n + est(c) : U32))
    case JPair{a, b}:
      work(a, work(b, n))
    case JLit{d}:
      n

# The size of a datum (as a tree), added to n, counted only up to lim.
def sz(d: S.D, stop: Bool, +n: U32, +lim: U32) -> U32:
  match d:
    case S.Atom{}:
      n
    case S.Pair{a, b}:
      match stop:
        case True{}:
          n
        case False{}:
          +m = sz(a, U32.is_le(lim, n), (n + 1 : U32), lim)
          sz(b, U32.is_le(lim, m), m, lim)

# the size of the jobs' inputs, as trees, up to lim
def insize(t: JT, +n: U32, +lim: U32) -> U32:
  match t:
    case JLeaf{Job{c, d, k}}:
      sz(d, U32.is_le(lim, n), n, lim)
    case JPair{a, b}:
      insize(a, insize(b, n, lim), lim)
    case JLit{d}:
      n

# A tree goes to the GPU when it has 2048 leaves or more (fewer lanes than
# that do not keep the GPU busy), work worth 2^28 forms or more (the GPU
# costs some 100 ms to start), and inputs of fewer pairs than a 64th of the
# work: answers come back at some 30 ns a pair, and answers tend to be as
# big as inputs (impl/MEASURED.md, section 5).
def light(+w: U32, +t: JT) -> Bool:
  U32.is_le(insize(t, 0, (w / 64 : U32)), (w / 64 : U32))

def wide3(ok: Bool, +w: U32, +t: JT) -> Bool:
  match ok:
    case True{}:
      light(w, t)
    case False{}:
      False{}

def wide2(+w: U32, +t: JT) -> Bool:
  wide3(U32.is_le(268435456, w), w, t)

def wide1(ok: Bool, +t: JT) -> Bool:
  match ok:
    case True{}:
      wide2(work(t, 0), t)
    case False{}:
      False{}

def wide(+t: JT) -> Bool:
  True{}

def offload(w: Bool, +t: JT, +f: T.Code, +m: T.Plan, +d: S.D, +c: Bool) -> IO(S.D):
  match w:
    case False{}:
      IO.pure(S.D, cpu(f, m, d, c))
    case True{}:
      do IO<S.D>:
        rs : List<&2, S.D> <- Gpu.run(flat(t, []))
        return answer(rs, t, f, m, d, c)

def fork(+f: T.Code, +m: T.Plan, +d: S.D, +c: Bool) -> IO(S.D):
  +t = collect(f, m, d, c)
  offload(wide(t), t, f, m, d, c)

def wrap(x: S.D, side: Bool) -> S.D:
  match side:
    case True{}:
      S.Pair{x, S.Atom{}}
    case False{}:
      S.Pair{S.Atom{}, x}

# The program, run as T.pexec runs it; trees of forks go to `fork`.
def drive(+f: T.Code, +m: T.Plan, +d: S.D, +c: Bool) -> IO(S.D):
  match f m:
    case T.Seq{p, q} T.PWalk2{a, b}:
      do IO<S.D>:
        x : S.D <- drive(p, a, d, False{})
        drive(q, b, x, False{})
    case T.Rep{p} T.PWalk1{a}:
      do IO<S.D>:
        x : S.D <- drive(p, a, d, False{})
        drive(p, a, x, False{})
    case T.On{p, x} T.PWalk1{a}:
      drive(x, a, T.get(p, d), False{})
    case T.Tst{t, b} T.PWalk1{a}:
      drive(b, a, d, T.pairq(T.done(T.exec(t, d, False{}), t)))
    case T.Sel{t, b} T.PWalk1{a}:
      drive(b, a, d, T.isp(t, d))
    case T.Alt{p, q} T.PWalk2{a, b}:
      match c:
        case True{}:
          drive(p, a, d, False{})
        case False{}:
          drive(q, b, d, False{})
    case T.Opt{p} T.PWalk1{a}:
      match c:
        case True{}:
          drive(p, a, d, False{})
        case False{}:
          IO.pure(S.D, d)
    case T.Opn{q} T.PWalk1{a}:
      match c:
        case True{}:
          IO.pure(S.D, d)
        case False{}:
          drive(q, a, d, False{})
    case T.KR{p} T.PWalk1{a}:
      do IO<S.D>:
        x : S.D <- drive(p, a, d, False{})
        return wrap(x, True{})
    case T.KL{q} T.PWalk1{a}:
      do IO<S.D>:
        x : S.D <- drive(q, a, d, False{})
        return wrap(x, False{})
    case T.Dup{p, q} T.PWalk2{a, b}:
      fork(T.Dup{p, q}, T.PWalk2{a, b}, d, c)
    case T.Dup{p, q} T.PFork{a, b}:
      fork(T.Dup{p, q}, T.PFork{a, b}, d, c)
    case T.Par{p, q} T.PWalk2{a, b}:
      fork(T.Par{p, q}, T.PWalk2{a, b}, d, c)
    case T.Par{p, q} T.PFork{a, b}:
      fork(T.Par{p, q}, T.PFork{a, b}, d, c)
    case T.Swp{p, q} T.PWalk2{a, b}:
      fork(T.Swp{p, q}, T.PWalk2{a, b}, d, c)
    case T.Swp{p, q} T.PFork{a, b}:
      fork(T.Swp{p, q}, T.PFork{a, b}, d, c)
    case f m:
      offload(True{}, JLeaf{Job{f, d, c}}, f, m, d, c)
