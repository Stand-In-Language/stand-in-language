# Telomare: the implementation the laws are said of.
#
#   Program   what the language accepts, after it is read: the floor's eight
#             forms, with If split in two (below) so that only the branch
#             taken is ever run.
#   run       the counted run: answer, steps, cells.
#   time      the most steps, from the program and the size of its input.
#   space     the most cells.
#   one       the answer on one core.
#   many      the same on every core.
#   gpu       the same on the GPU.
#   of        the program that is a function of the floor.
#
# Nothing here is @unsafe or foreign, and nothing here does IO: the command
# (impl/Main.bend) is another file.

import Base
import ../Spec.bend as S

# A program
# ---------

# If{t, b} runs t, then b with t's answer as the condition; Br{p, q} is
# where a condition is used: p where it is a pair, q where it is the atom.
# The reader only ever writes If{t, Br{p, q}}: the floor's If{t, p, q}. A Br
# anywhere else sees the atom for a condition, so every term of this type is
# still a program: it ends, and it is bounded.
type Program is Data:
  Same{}
  Drop{}
  Both{+p: Program, +q: Program}
  Left{}
  Right{}
  Then{+p: Program, +q: Program}
  If{+t: Program, +b: Program}
  Br{+p: Program, +q: Program}
  Twice{+p: Program}

# A form among its definitions, as a program: each call is the definition
# it calls, written out there. (So a program is as big as its function is
# with every call written out; impl/Link.bend runs a function of the floor
# without writing them out, and answers the same.)
def flat(+defs: List<&2, S.Form>, f: S.Form) -> Program:
  match defs f:
    case ds S.Same{}:
      Same{}
    case ds S.Drop{}:
      Drop{}
    case ds S.Both{p, q}:
      Both{flat(ds, p), flat(ds, q)}
    case ds S.Left{}:
      Left{}
    case ds S.Right{}:
      Right{}
    case ds S.Then{p, q}:
      Then{flat(ds, p), flat(ds, q)}
    case ds S.If{t, p, q}:
      If{flat(ds, t), Br{flat(ds, p), flat(ds, q)}}
    case ds S.Twice{p}:
      Twice{flat(ds, p)}
    case Nil{} S.Call{n}:
      Drop{}
    case Con{g, rest} S.Call{0n}:
      flat(rest, g)
    case Con{g, rest} S.Call{1n+k}:
      flat(rest, S.Call{k})

def of(f: S.F) -> Program:
  match f:
    case S.F{defs, body}:
      flat(defs, body)

# What a program answers: d is the datum, c the condition.
def sem(+f: Program, +d: S.D, c: S.D) -> S.D:
  match f:
    case Same{}:
      d
    case Drop{}:
      S.Atom{}
    case Both{p, q}:
      S.Pair{sem(p, d, S.Atom{}), sem(q, d, S.Atom{})}
    case Left{}:
      S.left(d)
    case Right{}:
      S.right(d)
    case Then{p, q}:
      sem(q, sem(p, d, S.Atom{}), S.Atom{})
    case If{t, b}:
      sem(b, d, sem(t, d, S.Atom{}))
    case Br{p, q}:
      match c:
        case S.Atom{}:
          sem(q, d, S.Atom{})
        case S.Pair{x, y}:
          sem(p, d, S.Atom{})
    case Twice{p}:
      sem(p, sem(p, d, S.Atom{}), S.Atom{})

# The counted run
# ---------------

# Steps: one for each form gone through (a Br is part of its If). On a
# program of the floor this is exactly the floor's work.
#
# Cells: what is held at the most, each datum counted as the tree it is.
#   a leaf form holds its input;
#   Both holds what both halves hold, and the pair it makes: the halves
#     need nothing of each other, so they may run at once;
#   Then and Twice hold the more of their two runs;
#   If holds its input beside the test, then what the branch holds.
def run.go(+f: Program, +d: S.D, c: S.D) -> S.Run:
  match f:
    case Same{}:
      S.Run{d, 1n, S.size(d)}
    case Drop{}:
      S.Run{S.Atom{}, 1n, S.size(d)}
    case Both{p, q}:
      +rp = run.go(p, d, S.Atom{})
      +rq = run.go(q, d, S.Atom{})
      S.Run{S.Pair{S.out(rp), S.out(rq)},
        1n+Nat.add(S.time(rp), S.time(rq)),
        1n+Nat.add(S.space(rp), S.space(rq))}
    case Left{}:
      S.Run{S.left(d), 1n, S.size(d)}
    case Right{}:
      S.Run{S.right(d), 1n, S.size(d)}
    case Then{p, q}:
      +rp = run.go(p, d, S.Atom{})
      +rq = run.go(q, S.out(rp), S.Atom{})
      S.Run{S.out(rq),
        1n+Nat.add(S.time(rp), S.time(rq)),
        Nat.max(S.space(rp), S.space(rq))}
    case If{t, b}:
      +rt = run.go(t, d, S.Atom{})
      +rb = run.go(b, d, S.out(rt))
      S.Run{S.out(rb),
        1n+Nat.add(S.time(rt), S.time(rb)),
        Nat.max(Nat.add(S.size(d), S.space(rt)), S.space(rb))}
    case Br{p, q}:
      match c:
        case S.Atom{}:
          run.go(q, d, S.Atom{})
        case S.Pair{x, y}:
          run.go(p, d, S.Atom{})
    case Twice{p}:
      +r1 = run.go(p, d, S.Atom{})
      +r2 = run.go(p, S.out(r1), S.Atom{})
      S.Run{S.out(r2),
        1n+Nat.add(S.time(r1), S.time(r2)),
        Nat.max(S.space(r1), S.space(r2))}

def run(+p: Program, +d: S.D) -> S.Run:
  run.go(p, d, S.Atom{})

# Bounds
# ------

def dec(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# How big an answer gets. A Mask says what a piece reads of its input, and
# how often: W{k} reads all of it k times over; MN{k, l, r} counts the pair
# itself k times, and reads its left by l and its right by r. Lin{m, g}
# says: the answer has at most the cells that m counts in the input, plus
# g (Bounds.bend: lin_ok). A step that takes a pair apart and puts the
# pieces back in another order reads each cell once, so a loop of it
# grows by its gain alone, not by doubling.
type Mask is Data:
  W{+k: Nat}
  MN{+k: Nat, +l: Mask, +r: Mask}

type Lin is Data:
  Lin{+m: Mask, +g: Nat}

def lmask(l: Lin) -> Mask:
  match l:
    case Lin{m, g}:
      m

def lgain(l: Lin) -> Nat:
  match l:
    case Lin{m, g}:
      g

# the most times any cell is read
def maxw(m: Mask) -> Nat:
  match m:
    case W{k}:
      k
    case MN{k, l, r}:
      Nat.max(k, Nat.max(maxw(l), maxw(r)))

# both read: the counts add
def madd(a: Mask, b: Mask) -> Mask:
  match a b:
    case W{x} W{y}:
      W{Nat.add(x, y)}
    case W{+x} MN{k, l, r}:
      MN{Nat.add(x, k), madd(W{x}, l), madd(W{x}, r)}
    case MN{k, l, r} W{+y}:
      MN{Nat.add(k, y), madd(l, W{y}), madd(r, W{y})}
    case MN{k, l, r} MN{j, u, v}:
      MN{Nat.add(k, j), madd(l, u), madd(r, v)}

# one or the other reads: the larger count
def mmax(a: Mask, b: Mask) -> Mask:
  match a b:
    case W{x} W{y}:
      W{Nat.max(x, y)}
    case W{+x} MN{k, l, r}:
      MN{Nat.max(x, k), mmax(W{x}, l), mmax(W{x}, r)}
    case MN{k, l, r} W{+y}:
      MN{Nat.max(k, y), mmax(l, W{y}), mmax(r, W{y})}
    case MN{k, l, r} MN{j, u, v}:
      MN{Nat.max(k, j), mmax(l, u), mmax(r, v)}

# every count w times over
def mscale(+w: Nat, m: Mask) -> Mask:
  match m:
    case W{k}:
      W{Nat.mul(k, w)}
    case MN{k, l, r}:
      MN{Nat.mul(k, w), mscale(w, l), mscale(w, r)}

def lboth(+a: Lin, +b: Lin) -> Lin:
  Lin{madd(lmask(a), lmask(b)), 1n+Nat.add(lgain(a), lgain(b))}

def lbr(+a: Lin, +b: Lin) -> Lin:
  Lin{mmax(lmask(a), lmask(b)), Nat.max(lgain(a), lgain(b))}

# b after a, knowing only how big a's answer is
def lseq(+a: Lin, +b: Lin) -> Lin:
  Lin{mscale(maxw(lmask(b)), lmask(a)),
    Nat.add(Nat.mul(lgain(a), maxw(lmask(b))), lgain(b))}

# b after p: after a walk, b's mask is put where the walk goes
def lthen(p: Program, +a: Lin, +b: Lin) -> Lin:
  match p:
    case Same{}:
      b
    case Drop{}:
      lseq(a, b)
    case Both{x, y}:
      lseq(a, b)
    case Left{}:
      Lin{MN{0n, lmask(b), W{0n}}, lgain(b)}
    case Right{}:
      Lin{MN{0n, W{0n}, lmask(b)}, lgain(b)}
    case Then{x, y}:
      lseq(a, b)
    case If{x, y}:
      lseq(a, b)
    case Br{x, y}:
      lseq(a, b)
    case Twice{x}:
      lseq(a, b)

def lin(f: Program) -> Lin:
  match f:
    case Same{}:
      Lin{W{1n}, 0n}
    case Drop{}:
      Lin{W{0n}, 0n}
    case Both{p, q}:
      lboth(lin(p), lin(q))
    case Left{}:
      Lin{MN{0n, W{1n}, W{0n}}, 0n}
    case Right{}:
      Lin{MN{0n, W{0n}, W{1n}}, 0n}
    case Then{+p, q}:
      lthen(p, lin(p), lin(q))
    case If{t, b}:
      lin(b)
    case Br{p, q}:
      lbr(lin(p), lin(q))
    case Twice{p}:
      +a = lin(p)
      lseq(a, a)

# The most cells in the answer, on an input of n cells.
def grow(+f: Program, +n: Nat) -> Nat:
  +l = lin(f)
  Nat.add(Nat.mul(n, maxw(lmask(l))), lgain(l))

# The most forms gone through (whatever the input).
def steps(f: Program) -> Nat:
  match f:
    case Same{}:
      1n
    case Drop{}:
      1n
    case Both{p, q}:
      1n+Nat.add(steps(p), steps(q))
    case Left{}:
      1n
    case Right{}:
      1n
    case Then{p, q}:
      1n+Nat.add(steps(p), steps(q))
    case If{t, b}:
      1n+Nat.add(steps(t), steps(b))
    case Br{p, q}:
      Nat.max(steps(p), steps(q))
    case Twice{p}:
      +s = steps(p)
      1n+Nat.add(s, s)

# The most cells held. (Twice: both rounds are inside the larger of the
# input and the first answer, so one look does for both.)
def cells(+f: Program, +n: Nat) -> Nat:
  match f:
    case Same{}:
      n
    case Drop{}:
      n
    case Both{p, q}:
      1n+Nat.add(cells(p, n), cells(q, n))
    case Left{}:
      n
    case Right{}:
      n
    case Then{p, q}:
      Nat.max(cells(p, n), cells(q, grow(p, n)))
    case If{t, b}:
      Nat.max(Nat.add(n, cells(t, n)), cells(b, n))
    case Br{p, q}:
      Nat.max(cells(p, n), cells(q, n))
    case Twice{p}:
      cells(p, Nat.max(n, grow(p, n)))

# The time bound counts more than the forms: the n cells of the input, which
# are taken in (and freed, where the program drops them), and the cells of
# the answer, which are given out. The floor's work counts neither, and a
# real run pays for both.
# forms: the size of the program itself. It is in both bounds, because a
# run reads its program once before it starts (compile), and holds it.
def forms(f: Program) -> Nat:
  match f:
    case Same{}:
      1n
    case Drop{}:
      1n
    case Both{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case Left{}:
      1n
    case Right{}:
      1n
    case Then{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case If{t, b}:
      1n+Nat.add(forms(t), forms(b))
    case Br{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case Twice{p}:
      1n+forms(p)

# time: the program, the input, the forms gone through, the answer.
def time(+p: Program, +n: Nat) -> Nat:
  Nat.add(forms(p), Nat.add(n, Nat.add(steps(p), grow(p, n))))

# space: the program, and the cells held at once.
def space(+p: Program, +n: Nat) -> Nat:
  Nat.add(forms(p), cells(p, n))

# The three chips
# ---------------

# The fast evaluator
# ==================
# `sem` above says what a program means. What runs is `exec` on the Code
# that `compile` makes of the program; impl/Fast.bend proves the two agree.
#
# Code is read, never taken apart (borrowed), and the data is owned and
# moved. Three things make it fast:
#   - Left/Right chains are one walk (Get, On);
#   - a Both whose halves read different halves of the input splits the
#     input instead of sharing it (Par, Swp), and a Both with a Drop half
#     moves it (KR, KL);
#   - Twice over `If{path, step, Same}` stops at the first failed test
#     (TwW under Sel/Opt; TwU is the same for `If{path, Same, step}`).

type Path is Data:
  PEnd{}
  PL{+r: Path}
  PR{+r: Path}

type Code is Data:
  Zap{}
  Get{+p: Path}
  On{+p: Path, +x: Code}
  Seq{+p: Code, +q: Code}
  Dup{+p: Code, +q: Code}
  Par{+p: Code, +q: Code}
  Swp{+p: Code, +q: Code}
  KR{+p: Code}
  KL{+q: Code}
  Sel{+t: Path, +b: Code}
  Tst{+t: Code, +b: Code}
  Alt{+p: Code, +q: Code}
  Opt{+p: Code}
  Opn{+q: Code}
  Rep{+p: Code}
  TwW{+t: Path, +o: Code}
  TwU{+t: Path, +o: Code}
  TwGW{+t: Code, +o: Code}
  TwGU{+t: Code, +o: Code}

def pairq(d: S.D) -> Bool:
  match d:
    case S.Atom{}:
      False{}
    case S.Pair{a, b}:
      True{}

def isp(+p: Path, +d: S.D) -> Bool:
  match p d:
    case PEnd{} S.Atom{}:
      False{}
    case PEnd{} S.Pair{a, b}:
      True{}
    case PL{r} S.Atom{}:
      False{}
    case PL{r} S.Pair{a, b}:
      isp(r, a)
    case PR{r} S.Atom{}:
      False{}
    case PR{r} S.Pair{a, b}:
      isp(r, b)

def get(+p: Path, d: S.D) -> S.D:
  match p:
    case PEnd{}:
      d
    case PL{r}:
      get(r, S.left(d))
    case PR{r}:
      get(r, S.right(d))

def exec(+f: Code, +d: S.D, c: Bool) -> S.D:
  match f:
    case Zap{}:
      S.Atom{}
    case Get{p}:
      get(p, d)
    case On{p, x}:
      exec(x, get(p, d), False{})
    case Seq{p, q}:
      exec(q, exec(p, d, False{}), False{})
    case Dup{p, q}:
      S.Pair{exec(p, d, False{}), exec(q, d, False{})}
    case Par{p, q}:
      match d:
        case S.Atom{}:
          S.Pair{exec(p, S.Atom{}, False{}), exec(q, S.Atom{}, False{})}
        case S.Pair{a, b}:
          S.Pair{exec(p, a, False{}), exec(q, b, False{})}
    case Swp{p, q}:
      match d:
        case S.Atom{}:
          S.Pair{exec(p, S.Atom{}, False{}), exec(q, S.Atom{}, False{})}
        case S.Pair{a, b}:
          S.Pair{exec(p, b, False{}), exec(q, a, False{})}
    case KR{p}:
      S.Pair{exec(p, d, False{}), S.Atom{}}
    case KL{q}:
      S.Pair{S.Atom{}, exec(q, d, False{})}
    case Sel{t, b}:
      exec(b, d, isp(t, d))
    case Tst{t, b}:
      exec(b, d, pairq(exec(t, d, False{})))
    case Alt{p, q}:
      match c:
        case True{}:
          exec(p, d, False{})
        case False{}:
          exec(q, d, False{})
    case Opt{p}:
      match c:
        case True{}:
          exec(p, d, False{})
        case False{}:
          d
    case Opn{q}:
      match c:
        case True{}:
          d
        case False{}:
          exec(q, d, False{})
    case Rep{p}:
      exec(p, exec(p, d, False{}), False{})
    case TwW{t, o}:
      +d1 = exec(o, d, True{})
      exec(o, d1, isp(t, d1))
    case TwU{t, o}:
      +d1 = exec(o, d, False{})
      exec(o, d1, isp(t, d1))
    case TwGW{t, o}:
      +d1 = exec(o, d, True{})
      exec(o, d1, pairq(exec(t, d1, False{})))
    case TwGU{t, o}:
      +d1 = exec(o, d, False{})
      exec(o, d1, pairq(exec(t, d1, False{})))

# what a compiled piece is seen as, by the pieces around it
type Shape is Data:
  HGet{+p: Path}
  HNil{}
  HOn{+p: Path, +x: Code}
  HOptT{+x: Code}
  HOptF{+x: Code}
  HWhen{+t: Path, +x: Code}
  HUnls{+t: Path, +x: Code}
  HWhenG{+t: Code, +x: Code}
  HUnlsG{+t: Code, +x: Code}
  HAny{+c: Code}

def code(s: Shape) -> Code:
  match s:
    case HGet{p}:
      Get{p}
    case HNil{}:
      Zap{}
    case HOn{p, x}:
      On{p, x}
    case HOptT{x}:
      Opt{x}
    case HOptF{x}:
      Opn{x}
    case HWhen{t, x}:
      Sel{t, Opt{x}}
    case HUnls{t, x}:
      Sel{t, Opn{x}}
    case HWhenG{t, x}:
      Tst{t, Opt{x}}
    case HUnlsG{t, x}:
      Tst{t, Opn{x}}
    case HAny{c}:
      c

def cat(p: Path, q: Path) -> Path:
  match p:
    case PEnd{}:
      q
    case PL{r}:
      PL{cat(r, q)}
    case PR{r}:
      PR{cat(r, q)}

def on(r: Path, x: Code) -> Code:
  match r:
    case PEnd{}:
      x
    case PL{s}:
      On{PL{s}, x}
    case PR{s}:
      On{PR{s}, x}

def then_get(p: Path, b: Shape) -> Shape:
  match b:
    case HGet{q}:
      HGet{cat(p, q)}
    case HNil{}:
      HNil{}
    case HOn{q, y}:
      HOn{cat(p, q), y}
    case HOptT{x}:
      HOn{p, Opt{x}}
    case HOptF{x}:
      HOn{p, Opn{x}}
    case HWhen{t, x}:
      HOn{p, Sel{t, Opt{x}}}
    case HUnls{t, x}:
      HOn{p, Sel{t, Opn{x}}}
    case HWhenG{t, x}:
      HOn{p, Tst{t, Opt{x}}}
    case HUnlsG{t, x}:
      HOn{p, Tst{t, Opn{x}}}
    case HAny{c}:
      HOn{p, c}

def mk_then(a: Shape, b: Shape) -> Shape:
  match a:
    case HGet{p}:
      then_get(p, b)
    case HNil{}:
      HAny{Seq{Zap{}, code(b)}}
    case HOn{p, x}:
      HOn{p, Seq{x, code(b)}}
    case HOptT{x}:
      HAny{Seq{Opt{x}, code(b)}}
    case HOptF{x}:
      HAny{Seq{Opn{x}, code(b)}}
    case HWhen{t, x}:
      HAny{Seq{Sel{t, Opt{x}}, code(b)}}
    case HUnls{t, x}:
      HAny{Seq{Sel{t, Opn{x}}, code(b)}}
    case HWhenG{t, x}:
      HAny{Seq{Tst{t, Opt{x}}, code(b)}}
    case HUnlsG{t, x}:
      HAny{Seq{Tst{t, Opn{x}}, code(b)}}
    case HAny{c}:
      HAny{Seq{c, code(b)}}

# which half of its input a piece reads
type Side is Data:
  SL{+c: Code}
  SR{+c: Code}
  SN{}
  SX{+c: Code}

def side_get(p: Path) -> Side:
  match p:
    case PEnd{}:
      SX{Get{PEnd{}}}
    case PL{r}:
      SL{Get{r}}
    case PR{r}:
      SR{Get{r}}

def side_on(p: Path, x: Code) -> Side:
  match p:
    case PEnd{}:
      SX{On{PEnd{}, x}}
    case PL{r}:
      SL{on(r, x)}
    case PR{r}:
      SR{on(r, x)}

def side(s: Shape) -> Side:
  match s:
    case HGet{p}:
      side_get(p)
    case HNil{}:
      SN{}
    case HOn{p, x}:
      side_on(p, x)
    case HOptT{x}:
      SX{Opt{x}}
    case HOptF{x}:
      SX{Opn{x}}
    case HWhen{t, x}:
      SX{Sel{t, Opt{x}}}
    case HUnls{t, x}:
      SX{Sel{t, Opn{x}}}
    case HWhenG{t, x}:
      SX{Tst{t, Opt{x}}}
    case HUnlsG{t, x}:
      SX{Tst{t, Opn{x}}}
    case HAny{c}:
      SX{c}

def both(a: Side, b: Side) -> Shape:
  match a b:
    case SL{x} SL{y}:
      HOn{PL{PEnd{}}, Dup{x, y}}
    case SL{x} SR{y}:
      HAny{Par{x, y}}
    case SL{x} SN{}:
      HOn{PL{PEnd{}}, KR{x}}
    case SL{x} SX{y}:
      HAny{Dup{On{PL{PEnd{}}, x}, y}}
    case SR{x} SL{y}:
      HAny{Swp{x, y}}
    case SR{x} SR{y}:
      HOn{PR{PEnd{}}, Dup{x, y}}
    case SR{x} SN{}:
      HOn{PR{PEnd{}}, KR{x}}
    case SR{x} SX{y}:
      HAny{Dup{On{PR{PEnd{}}, x}, y}}
    case SN{} SL{y}:
      HOn{PL{PEnd{}}, KL{y}}
    case SN{} SR{y}:
      HOn{PR{PEnd{}}, KL{y}}
    case SN{} SN{}:
      HAny{KR{Zap{}}}
    case SN{} SX{y}:
      HAny{KL{y}}
    case SX{x} SL{y}:
      HAny{Dup{x, On{PL{PEnd{}}, y}}}
    case SX{x} SR{y}:
      HAny{Dup{x, On{PR{PEnd{}}, y}}}
    case SX{x} SN{}:
      HAny{KR{x}}
    case SX{x} SX{y}:
      HAny{Dup{x, y}}

def mk_both(a: Shape, b: Shape) -> Shape:
  both(side(a), side(b))

def isid_get(p: Path) -> Bool:
  match p:
    case PEnd{}:
      True{}
    case PL{r}:
      False{}
    case PR{r}:
      False{}

def isid(s: Shape) -> Bool:
  match s:
    case HGet{p}:
      isid_get(p)
    case HNil{}:
      False{}
    case HOn{p, x}:
      False{}
    case HOptT{x}:
      False{}
    case HOptF{x}:
      False{}
    case HWhen{t, x}:
      False{}
    case HUnls{t, x}:
      False{}
    case HWhenG{t, x}:
      False{}
    case HUnlsG{t, x}:
      False{}
    case HAny{c}:
      False{}

def alt(ia: Bool, ib: Bool, a: Code, b: Code) -> Shape:
  match ia ib:
    case True{} True{}:
      HOptT{a}
    case False{} True{}:
      HOptT{a}
    case True{} False{}:
      HOptF{b}
    case False{} False{}:
      HAny{Alt{a, b}}

def mk_alt(+a: Shape, +b: Shape) -> Shape:
  alt(isid(a), isid(b), code(a), code(b))

def if_path(p: Path, b: Shape) -> Shape:
  match b:
    case HGet{q}:
      HAny{Sel{p, Get{q}}}
    case HNil{}:
      HAny{Sel{p, Zap{}}}
    case HOn{q, y}:
      HAny{Sel{p, On{q, y}}}
    case HOptT{x}:
      HWhen{p, x}
    case HOptF{x}:
      HUnls{p, x}
    case HWhen{t, x}:
      HAny{Sel{p, Sel{t, Opt{x}}}}
    case HUnls{t, x}:
      HAny{Sel{p, Sel{t, Opn{x}}}}
    case HWhenG{t, x}:
      HAny{Sel{p, Tst{t, Opt{x}}}}
    case HUnlsG{t, x}:
      HAny{Sel{p, Tst{t, Opn{x}}}}
    case HAny{c}:
      HAny{Sel{p, c}}

# a test that is not a walk
def if_code(tc: Code, b: Shape) -> Shape:
  match b:
    case HGet{q}:
      HAny{Tst{tc, Get{q}}}
    case HNil{}:
      HAny{Tst{tc, Zap{}}}
    case HOn{q, y}:
      HAny{Tst{tc, On{q, y}}}
    case HOptT{x}:
      HWhenG{tc, x}
    case HOptF{x}:
      HUnlsG{tc, x}
    case HWhen{t, x}:
      HAny{Tst{tc, Sel{t, Opt{x}}}}
    case HUnls{t, x}:
      HAny{Tst{tc, Sel{t, Opn{x}}}}
    case HWhenG{t, x}:
      HAny{Tst{tc, Tst{t, Opt{x}}}}
    case HUnlsG{t, x}:
      HAny{Tst{tc, Tst{t, Opn{x}}}}
    case HAny{c}:
      HAny{Tst{tc, c}}

def mk_if(t: Shape, b: Shape) -> Shape:
  match t:
    case HGet{p}:
      if_path(p, b)
    case HNil{}:
      if_code(Zap{}, b)
    case HOn{p, x}:
      if_code(On{p, x}, b)
    case HOptT{x}:
      if_code(Opt{x}, b)
    case HOptF{x}:
      if_code(Opn{x}, b)
    case HWhen{u, x}:
      if_code(Sel{u, Opt{x}}, b)
    case HUnls{u, x}:
      if_code(Sel{u, Opn{x}}, b)
    case HWhenG{u, x}:
      if_code(Tst{u, Opt{x}}, b)
    case HUnlsG{u, x}:
      if_code(Tst{u, Opn{x}}, b)
    case HAny{c}:
      if_code(c, b)

# Twice of a walk: the walk is not written out twice (a tower of Twice
# would write it 2^k times); it is run twice.
def twice_get(p: Path) -> Shape:
  match p:
    case PEnd{}:
      HGet{PEnd{}}
    case PL{r}:
      HAny{Rep{Get{PL{r}}}}
    case PR{r}:
      HAny{Rep{Get{PR{r}}}}

def mk_twice(a: Shape) -> Shape:
  match a:
    case HGet{p}:
      twice_get(p)
    case HNil{}:
      HNil{}
    case HOn{+p, +x}:
      HAny{Rep{On{p, x}}}
    case HOptT{x}:
      HAny{Rep{Opt{x}}}
    case HOptF{x}:
      HAny{Rep{Opn{x}}}
    case HWhen{+t, x}:
      HWhen{t, TwW{t, Opt{x}}}
    case HUnls{+t, x}:
      HUnls{t, TwU{t, Opn{x}}}
    case HWhenG{+t, x}:
      HWhenG{t, TwGW{t, Opt{x}}}
    case HUnlsG{+t, x}:
      HUnlsG{t, TwGU{t, Opn{x}}}
    case HAny{c}:
      HAny{Rep{c}}

def compile(f: Program) -> Shape:
  match f:
    case Same{}:
      HGet{PEnd{}}
    case Drop{}:
      HNil{}
    case Both{p, q}:
      mk_both(compile(p), compile(q))
    case Left{}:
      HGet{PL{PEnd{}}}
    case Right{}:
      HGet{PR{PEnd{}}}
    case Then{p, q}:
      mk_then(compile(p), compile(q))
    case If{t, b}:
      mk_if(compile(t), compile(b))
    case Br{p, q}:
      mk_alt(compile(p), compile(q))
    case Twice{p}:
      mk_twice(compile(p))

# r, read after the code is done with: keeps the code borrowed in exec
def done(r: S.D, f: Code) -> S.D:
  match f:
    case Zap{}:
      r
    case Get{p}:
      r
    case On{p, x}:
      r
    case Seq{p, q}:
      r
    case Dup{p, q}:
      r
    case Par{p, q}:
      r
    case Swp{p, q}:
      r
    case KR{p}:
      r
    case KL{q}:
      r
    case Sel{t, b}:
      r
    case Tst{t, b}:
      r
    case Alt{p, q}:
      r
    case Opt{p}:
      r
    case Opn{q}:
      r
    case Rep{p}:
      r
    case TwW{t, o}:
      r
    case TwU{t, o}:
      r
    case TwGW{t, o}:
      r
    case TwGU{t, o}:
      r

def go(+c: Code, +d: S.D) -> S.D:
  done(exec(c, d, False{}), c)

def one(+p: Program, +d: S.D) -> S.D:
  go(code(compile(p)), d)

# Every core
# ==========
# `pexec` is `exec` with a parallel let at a fork (Par, Swp, Dup) whose two
# halves are both heavy. A fork costs microseconds, so the rest runs in
# `exec`, which has no parallel let and so runs as a plain loop.
#
# weight: forms a piece may go through, counted on the code (a doubling
# doubles it), capped so it stays a small number.

def wsum(a: U32, b: U32) -> U32:
  U32.min(65536, (a + b : U32))

def wdbl(a: U32) -> U32:
  U32.min(65536, (a * 2 : U32))

# Where the forks are, found once: PRun, nothing forks in here; PWalk1 and
# PWalk2, something below does; PFork, this node does.
type Plan is Data:
  PRun{}
  PWalk1{+a: Plan}
  PWalk2{+a: Plan, +b: Plan}
  PFork{+a: Plan, +b: Plan}

def walk1(a: Plan) -> Plan:
  match a:
    case PRun{}:
      PRun{}
    case PWalk1{x}:
      PWalk1{PWalk1{x}}
    case PWalk2{x, y}:
      PWalk1{PWalk2{x, y}}
    case PFork{x, y}:
      PWalk1{PFork{x, y}}

def walk2(a: Plan, b: Plan) -> Plan:
  match a b:
    case PRun{} PRun{}:
      PRun{}
    case x y:
      PWalk2{x, y}

# a piece weighed and planned
type WP is Data:
  WP{+w: U32, +m: Plan}

def wp0() -> WP:
  WP{1, PRun{}}

def wp1(a: WP) -> WP:
  match a:
    case WP{w, m}:
      WP{wsum(1, w), walk1(m)}

def wp2(a: WP, b: WP) -> WP:
  match a b:
    case WP{w, m} WP{v, n}:
      WP{wsum(w, v), walk2(m, n)}

def wpd(a: WP) -> WP:
  match a:
    case WP{w, m}:
      WP{wdbl(w), walk1(m)}

# heavy: worth a core of its own (the bound is measured: impl/MEASURED.md)
def heavy(w: U32) -> Bool:
  U32.is_le(4096, w)

def fork2(hp: Bool, hq: Bool, a: Plan, b: Plan) -> Plan:
  match hp hq:
    case True{} True{}:
      PFork{a, b}
    case True{} False{}:
      walk2(a, b)
    case False{} True{}:
      walk2(a, b)
    case False{} False{}:
      walk2(a, b)

def wpf(a: WP, b: WP) -> WP:
  match a b:
    case WP{+w, m} WP{+v, n}:
      WP{wsum(1, wsum(w, v)), fork2(heavy(w), heavy(v), m, n)}

def w2(a: WP) -> U32:
  match a:
    case WP{w, m}:
      wdbl(w)

def planof(a: WP) -> Plan:
  match a:
    case WP{w, m}:
      m

# A fork that shares its input (Dup) makes its halves count on the same
# cells from different cores, which is slow: it must be much heavier to
# be worth it.
def heavier(w: U32) -> Bool:
  U32.is_le(65536, w)

def wpg(a: WP, b: WP) -> WP:
  match a b:
    case WP{+w, m} WP{+v, n}:
      WP{wsum(1, wsum(w, v)), fork2(heavier(w), heavier(v), m, n)}

def weigh(c: Code) -> WP:
  match c:
    case Zap{}:
      wp0()
    case Get{p}:
      wp0()
    case On{p, x}:
      wp1(weigh(x))
    case Seq{p, q}:
      wp2(weigh(p), weigh(q))
    case Dup{p, q}:
      wpg(weigh(p), weigh(q))
    case Par{p, q}:
      wpf(weigh(p), weigh(q))
    case Swp{p, q}:
      wpf(weigh(p), weigh(q))
    case KR{p}:
      wp1(weigh(p))
    case KL{q}:
      wp1(weigh(q))
    case Sel{t, b}:
      wp1(weigh(b))
    case Tst{t, b}:
      wp2(weigh(t), weigh(b))
    case Alt{p, q}:
      wp2(weigh(p), weigh(q))
    case Opt{p}:
      wp1(weigh(p))
    case Opn{q}:
      wp1(weigh(q))
    case Rep{p}:
      wpd(weigh(p))
    case TwW{t, o}:
      WP{w2(weigh(o)), PRun{}}
    case TwU{t, o}:
      WP{w2(weigh(o)), PRun{}}
    case TwGW{t, o}:
      WP{w2(wp2(weigh(t), weigh(o))), PRun{}}
    case TwGU{t, o}:
      WP{w2(wp2(weigh(t), weigh(o))), PRun{}}

def plan(c: Code) -> Plan:
  planof(weigh(c))

def pexec(+f: Code, +m: Plan, +d: S.D, c: Bool) -> S.D:
  match f m:
    case Zap{} _:
      S.Atom{}
    case Get{p} _:
      get(p, d)
    case On{p, x} PWalk1{a}:
      pexec(x, a, get(p, d), False{})
    case On{p, x} _:
      exec(x, get(p, d), False{})
    case Seq{p, q} PWalk2{a, b}:
      pexec(q, b, pexec(p, a, d, False{}), False{})
    case Seq{p, q} _:
      exec(q, exec(p, d, False{}), False{})
    case Dup{p, q} PWalk2{a, b}:
      S.Pair{pexec(p, a, d, False{}), pexec(q, b, d, False{})}
    case Dup{p, q} PFork{a, b}:
      u v = pexec(p, a, d, False{}) pexec(q, b, d, False{})
      S.Pair{u, v}
    case Dup{p, q} _:
      S.Pair{exec(p, d, False{}), exec(q, d, False{})}
    case Par{p, q} PWalk2{a, b}:
      match d:
        case S.Atom{}:
          S.Pair{pexec(p, a, S.Atom{}, False{}), pexec(q, b, S.Atom{}, False{})}
        case S.Pair{x, y}:
          S.Pair{pexec(p, a, x, False{}), pexec(q, b, y, False{})}
    case Par{p, q} PFork{a, b}:
      match d:
        case S.Atom{}:
          u v = pexec(p, a, S.Atom{}, False{}) pexec(q, b, S.Atom{}, False{})
          S.Pair{u, v}
        case S.Pair{x, y}:
          u v = pexec(p, a, x, False{}) pexec(q, b, y, False{})
          S.Pair{u, v}
    case Par{p, q} _:
      match d:
        case S.Atom{}:
          S.Pair{exec(p, S.Atom{}, False{}), exec(q, S.Atom{}, False{})}
        case S.Pair{x, y}:
          S.Pair{exec(p, x, False{}), exec(q, y, False{})}
    case Swp{p, q} PWalk2{a, b}:
      match d:
        case S.Atom{}:
          S.Pair{pexec(p, a, S.Atom{}, False{}), pexec(q, b, S.Atom{}, False{})}
        case S.Pair{x, y}:
          S.Pair{pexec(p, a, y, False{}), pexec(q, b, x, False{})}
    case Swp{p, q} PFork{a, b}:
      match d:
        case S.Atom{}:
          u v = pexec(p, a, S.Atom{}, False{}) pexec(q, b, S.Atom{}, False{})
          S.Pair{u, v}
        case S.Pair{x, y}:
          u v = pexec(p, a, y, False{}) pexec(q, b, x, False{})
          S.Pair{u, v}
    case Swp{p, q} _:
      match d:
        case S.Atom{}:
          S.Pair{exec(p, S.Atom{}, False{}), exec(q, S.Atom{}, False{})}
        case S.Pair{x, y}:
          S.Pair{exec(p, y, False{}), exec(q, x, False{})}
    case KR{p} PWalk1{a}:
      S.Pair{pexec(p, a, d, False{}), S.Atom{}}
    case KR{p} _:
      S.Pair{exec(p, d, False{}), S.Atom{}}
    case KL{q} PWalk1{a}:
      S.Pair{S.Atom{}, pexec(q, a, d, False{})}
    case KL{q} _:
      S.Pair{S.Atom{}, exec(q, d, False{})}
    case Sel{t, b} PWalk1{a}:
      pexec(b, a, d, isp(t, d))
    case Sel{t, b} _:
      exec(b, d, isp(t, d))
    case Tst{t, b} PWalk1{a}:
      pexec(b, a, d, pairq(exec(t, d, False{})))
    case Tst{t, b} _:
      exec(b, d, pairq(exec(t, d, False{})))
    case Alt{p, q} PWalk2{a, b}:
      match c:
        case True{}:
          pexec(p, a, d, False{})
        case False{}:
          pexec(q, b, d, False{})
    case Alt{p, q} _:
      match c:
        case True{}:
          exec(p, d, False{})
        case False{}:
          exec(q, d, False{})
    case Opt{p} PWalk1{a}:
      match c:
        case True{}:
          pexec(p, a, d, False{})
        case False{}:
          d
    case Opt{p} _:
      match c:
        case True{}:
          exec(p, d, False{})
        case False{}:
          d
    case Opn{q} PWalk1{a}:
      match c:
        case True{}:
          d
        case False{}:
          pexec(q, a, d, False{})
    case Opn{q} _:
      match c:
        case True{}:
          d
        case False{}:
          exec(q, d, False{})
    case Rep{p} PWalk1{a}:
      pexec(p, a, pexec(p, a, d, False{}), False{})
    case Rep{p} _:
      exec(p, exec(p, d, False{}), False{})
    case TwW{t, o} _:
      +d1 = exec(o, d, True{})
      exec(o, d1, isp(t, d1))
    case TwU{t, o} _:
      +d1 = exec(o, d, False{})
      exec(o, d1, isp(t, d1))
    case TwGW{t, o} _:
      +d1 = exec(o, d, True{})
      exec(o, d1, pairq(exec(t, d1, False{})))
    case TwGU{t, o} _:
      +d1 = exec(o, d, False{})
      exec(o, d1, pairq(exec(t, d1, False{})))

# r, read after the plan is done with (as `done` is for the code)
def done2(r: S.D, m: Plan) -> S.D:
  match m:
    case PRun{}:
      r
    case PWalk1{a}:
      r
    case PWalk2{a, b}:
      r
    case PFork{a, b}:
      r

def pgo2(+c: Code, +m: Plan, +d: S.D) -> S.D:
  done2(done(pexec(c, m, d, False{}), c), m)

def pgo(+c: Code, +d: S.D) -> S.D:
  pgo2(c, plan(c), d)

def many(+p: Program, +d: S.D) -> S.D:
  pgo(code(compile(p)), d)

# The GPU: the same forking evaluator, handed to the device by `!`.
def gpu(+p: Program, +d: S.D) -> S.D:
  pgo!(code(compile(p)), d)
