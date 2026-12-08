import Base
import ../Spec.bend as S
import ../impl/Telomare.bend as T
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R
import ../closer/tel/Loc.bend as L
import ../closer/tel/Text.bend as Tx
import ../closer/tel/Term.bend as Tm
import ../closer/Term.bend as Ts
import ../closer/Load.bend as Ld
import ../closer/Comp.bend as Cp
import ../closer/Code.bend as Cd
import ../closer/Expr.bend as X
import ../closer/Data.bend as D
import ../closer/Main.bend as Mn
import ./Cat.bend as C
import ./Back.bend as B
import ./NoAdj.bend as N

# trip: a program's way through the tiers of the functor, printed a tier at
# a time, for a reader (the telomare-laws deck's animations show these
# texts, as printed). It computes and prints; it proves nothing.
#
#   trip tiers FILE.tel [LINE]   the .tel text; the front end's lambda term;
#                                what Comp.bend reads it as (or why it
#                                refuses); the floor function Code.bend
#                                writes; G of it, a term of regular
#                                Telomare's core; the reference machine on
#                                that term and what S.mean says; F of it,
#                                back on the floor; T.one, T.many and T.gpu
#                                on the floor function. The datum is the
#                                session's call on LINE (default "hi") with
#                                state 0; LINE "-" is its first call, on 0.
#   trip outside FILE.tel        terms of the core G did not write, and what
#                                F says of each
#   trip upto FILE.tel           as tiers, as far as G's term: nothing is run
#   trip bot                     bot: what the machine does with it, and F
#
# Each part begins with a line "@@ name". Data is written as pairs; in the
# left half of a pair, the datum n pairs deep on the left is written n (a
# number, a character: 2 is ((0, 0), 0)), so the line "hi" is
# (104, (105, 0)).

# Data and core terms, as text
# ----------------------------

def dat.pick(m: Maybe<&2, U32>, +a: String, +b: String) -> String:
  match m:
    case Some{n}:
      U32.show(n)
    case None{}:
      "(" ++ a ++ ", " ++ b ++ ")"

# A datum as pairs; in the left half of a pair, a number n is written n.
def dat.at(+d: S.D, +left: Bool) -> String:
  match d:
    case S.Atom{}:
      "0"
    case S.Pair{+a, +b}:
      dat.pick(Bool.pick(Maybe<&2, U32>, left, D.to.u32(S.Pair{a, b}), None{}), dat.at(a, True{}), dat.at(b, False{}))

def dat(+d: S.D) -> String:
  dat.at(d, False{})

# A core value that is data, as data; anything else as a term.
def to.d.pair(a: Maybe<&2, S.D>, b: Maybe<&2, S.D>) -> Maybe<&2, S.D>:
  match a:
    case Some{x}:
      match b:
        case Some{y}:
          Some{S.Pair{x, y}}
        case None{}:
          None{}
    case None{}:
      None{}

def to.d(v: Co.V) -> Maybe<&2, S.D>:
  match v:
    case Co.VZero{}:
      Some{S.Atom{}}
    case Co.VPair{a, b}:
      to.d.pair(to.d(a), to.d(b))
    case _:
      None{}

def defer.tag(+fi: U32) -> String:
  Bool.pick(String, U32.is_eq(fi, 0), "", U32.show(fi))

# A core term on one line, in master's names.
def flat(x: Co.V) -> String:
  match x:
    case Co.VZero{}:
      "Zero"
    case Co.VEnv{}:
      "Env"
    case Co.VGate{}:
      "Gate"
    case Co.VPair{a, b}:
      "Pair(" ++ flat(a) ++ ", " ++ flat(b) ++ ")"
    case Co.VSetEnv{y}:
      "SetEnv(" ++ flat(y) ++ ")"
    case Co.VDefer{+fi, y}:
      "Defer" ++ defer.tag(fi) ++ "(" ++ flat(y) ++ ")"
    case Co.VLeft{y}:
      "PLeft(" ++ flat(y) ++ ")"
    case Co.VRight{y}:
      "PRight(" ++ flat(y) ++ ")"
    case Co.VAbort{o, m}:
      "Abort(" ++ flat(m) ++ ")"

def nodes(x: Co.V) -> Nat:
  match x:
    case Co.VPair{a, b}:
      1n+Nat.add(nodes(a), nodes(b))
    case Co.VSetEnv{y}:
      1n+nodes(y)
    case Co.VDefer{fi, y}:
      1n+nodes(y)
    case Co.VLeft{y}:
      1n+nodes(y)
    case Co.VRight{y}:
      1n+nodes(y)
    case Co.VAbort{o, m}:
      1n+nodes(m)
    case _:
      1n

# A core term over lines: what fits in what is left of a line of 64 stays
# on it; a pair that does not is broken, its halves one level in, each on
# a line of its own.
def fits(+x: Co.V, +ind: Nat) -> Bool:
  Nat.is_le(Nat.add(String.length(flat(x)), ind), 64n)

def pair.pick(fit: Bool, one: String, a: String, b: String, +ind: Nat) -> String:
  match fit:
    case True{}:
      one
    case False{}:
      "Pair(\n" ++ String.repeat(" ", Nat.add(ind, 2n)) ++ a ++ ",\n" ++ String.repeat(" ", Nat.add(ind, 2n)) ++ b ++ ")"

def pretty(x: Co.V, +ind: Nat) -> String:
  match x:
    case Co.VPair{+a, +b}:
      pair.pick(fits(Co.VPair{a, b}, ind), flat(Co.VPair{a, b}), pretty(a, Nat.add(ind, 2n)), pretty(b, Nat.add(ind, 2n)), ind)
    case Co.VSetEnv{y}:
      "SetEnv(" ++ pretty(y, ind) ++ ")"
    case Co.VDefer{+fi, y}:
      "Defer" ++ defer.tag(fi) ++ "(" ++ pretty(y, ind) ++ ")"
    case Co.VLeft{y}:
      "PLeft(" ++ pretty(y, ind) ++ ")"
    case Co.VRight{y}:
      "PRight(" ++ pretty(y, ind) ++ ")"
    case Co.VAbort{o, m}:
      "Abort(" ++ pretty(m, ind) ++ ")"
    case Co.VZero{}:
      "Zero"
    case Co.VEnv{}:
      "Env"
    case Co.VGate{}:
      "Gate"

# A core value: the datum it is, or the term.
def value.of(m: Maybe<&2, S.D>, +v: Co.V) -> String:
  match m:
    case Some{d}:
      dat(d)
    case None{}:
      flat(v)

def value(+v: Co.V) -> String:
  value.of(to.d(v), v)

# Floor functions, form for form
# ------------------------------

def form.eq(a: S.Form, b: S.Form) -> Bool:
  match a b:
    case S.Same{} S.Same{}:
      True{}
    case S.Drop{} S.Drop{}:
      True{}
    case S.Left{} S.Left{}:
      True{}
    case S.Right{} S.Right{}:
      True{}
    case S.Both{p, q} S.Both{r, s}:
      form.eq(p, r) && form.eq(q, s)
    case S.Then{p, q} S.Then{r, s}:
      form.eq(p, r) && form.eq(q, s)
    case S.If{t, p, q} S.If{u, r, s}:
      form.eq(t, u) && (form.eq(p, r) && form.eq(q, s))
    case S.Twice{p} S.Twice{r}:
      form.eq(p, r)
    case S.Call{n} S.Call{k}:
      Nat.is_eq(n, k)
    case _ _:
      False{}

def forms.eq(xs: List<&2, S.Form>, ys: List<&2, S.Form>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xr} Con{y, yr}:
      form.eq(x, y) && forms.eq(xr, yr)
    case _ _:
      False{}

def fn.eq(a: S.F, b: S.F) -> Bool:
  match a b:
    case S.F{ds, x} S.F{es, y}:
      forms.eq(ds, es) && form.eq(x, y)

def yes(b: Bool) -> String:
  Bool.pick(String, b, "yes", "no")

# The parts
# ---------

def sec(+name: String, body: String) -> String:
  "@@ " ++ name ++ "\n" ++ body ++ "\n"

# The machine's end, against what S.mean says.
def machine.end(st: R.St, +want: String) -> String:
  match st:
    case R.SDone{+v, c}:
      "answer  " ++ value(v) ++ "\nsteps   " ++ U32.show(R.cost.steps(c)) ++ "\nS.mean(f, d)  " ++ want ++ "\nthe same: " ++ yes(String.eq(value(v), want))
    case R.SErr{m, c}:
      "the machine broke: " ++ m ++ "\nsteps   " ++ U32.show(R.cost.steps(c)) ++ "\nS.mean(f, d)  " ++ want
    case R.SEval{x, e, ks, c}:
      "not done"
    case R.SRet{v, ks, c}:
      "not done"

def back.end(m: Maybe<&2, S.F>, +f: S.F) -> String:
  match m:
    case Some{+g}:
      "F(G(f)) =\n" ++ D.floor.text(g) ++ "F(G(f)) is f, form for form: " ++ yes(fn.eq(g, f))
    case None{}:
      "F(G(f)) = None: F reads nothing back"

def said(m: Maybe<&2, S.F>) -> String:
  match m:
    case Some{g}:
      "F reads back a floor function:\n" ++ D.floor.text(g)
    case None{}:
      "F = None: refused, G did not write this term"

# Whether x has a PLeft.
def has.left(x: Co.V) -> Bool:
  match x:
    case Co.VLeft{y}:
      True{}
    case Co.VPair{a, b}:
      has.left(a) || has.left(b)
    case Co.VSetEnv{y}:
      has.left(y)
    case Co.VDefer{fi, y}:
      has.left(y)
    case Co.VRight{y}:
      has.left(y)
    case _:
      False{}

# x with one node changed: its first PLeft, read left to right, made
# PRight; x as it is if it has none.
def flip(x: Co.V) -> Co.V:
  match x:
    case Co.VLeft{y}:
      Co.VRight{y}
    case Co.VPair{+a, +b}:
      Bool.pick(Co.V, has.left(a), Co.VPair{flip(a), b}, Co.VPair{a, flip(b)})
    case Co.VSetEnv{y}:
      Co.VSetEnv{flip(y)}
    case Co.VDefer{fi, y}:
      Co.VDefer{fi, flip(y)}
    case Co.VRight{y}:
      Co.VRight{flip(y)}
    case Co.VAbort{o, m}:
      Co.VAbort{o, m}
    case Co.VZero{}:
      Co.VZero{}
    case Co.VEnv{}:
      Co.VEnv{}
    case Co.VGate{}:
      Co.VGate{}

# A term G did not write, and what F says of it.
def outside.one(+name: String, +how: String, +x: Co.V) -> String:
  sec(name, how ++ "\nnodes " ++ Nat.show(nodes(x)) ++ "\n" ++ pretty(x, 0n) ++ "\n" ++ said(B.Back(x)))

def outside(+f: S.F) -> String:
  outside.one("changed", "G(f) with one node changed: its first PLeft, read left to right, made PRight", flip(C.G(f)))
    ++ outside.one("abort", "Abort(Zero): what a refinement check that fails becomes in the core", Co.VAbort{L.unknown.origin(), Co.VZero{}})
    ++ outside.one("bot", "bot (adj/NoAdj.bend): PLeft of a gate", N.bot())

def forms.of(f: S.F) -> Nat:
  match f:
    case S.F{ds, body}:
      Nat.add(Cd.forms.all(ds), Cd.forms(body))

# The floor function f, on through the tiers: G, the machine, F, the
# evaluators. d is the datum.
def onward(+f: S.F, +d: S.D) -> String:
  sec("floor", "floor forms " ++ Nat.show(forms.of(f)) ++ "\n" ++ D.floor.text(f))
    ++ sec("core", "nodes " ++ Nat.show(nodes(C.G(f))) ++ "\n" ++ pretty(C.G(f), 0n))
    ++ sec("machine", "d       " ++ dat(d) ++ "\nfuel    C.Fuel(f, d, 1) = " ++ Nat.show(C.Fuel(f, d, 1n)) ++ "\n"
      ++ machine.end(R.run.go(C.Fuel(f, d, 1n), C.at(C.G(f), d)), dat(S.mean(f, d))))
    ++ sec("back", back.end(B.Back(C.G(f)), f))
    ++ sec("evals", "d                    " ++ dat(d) ++ "\nS.mean(f, d)         " ++ dat(S.mean(f, d))
      ++ "\nT.one(T.of(f), d)    " ++ dat(T.one(T.of(f), d))
      ++ "\nT.many(T.of(f), d)   " ++ dat(T.many(T.of(f), d))
      ++ "\nT.gpu(T.of(f), d)    " ++ dat(T.gpu(T.of(f), d)))

# The datum of a session's call on a line, with state 0; "-" is its first
# call, on 0.
def datum.of(first: Bool, +line: String) -> S.D:
  match first:
    case True{}:
      S.Atom{}
    case False{}:
      S.Pair{D.of.string(line), S.Atom{}}

# What follows the floor: 2, terms G did not write; 3, G's term and
# nothing run; else every tier.
def floor.of(+what: U32, +f: S.F, +line: String) -> String:
  match what:
    case 2:
      sec("floor", D.floor.text(f)) ++ outside(f)
    case 3:
      sec("floor", "floor forms " ++ Nat.show(forms.of(f)) ++ "\n" ++ D.floor.text(f)) ++ sec("core", "nodes " ++ Nat.show(nodes(C.G(f))) ++ "\n" ++ pretty(C.G(f), 0n))
    case _:
      onward(f, datum.of(String.eq(line, "-"), line))

def after.expr(r: Result<&2, &2, String, X.Prog>, +t: Tm.T<Nat>, +what: U32, +line: String) -> String:
  match r:
    case Fail{why}:
      sec("refused", "Comp.bend: " ++ why)
    case Done{+p}:
      sec("expr", Mn.prog.show(p)) ++ sec("size", Mn.sizes(t, p)) ++ floor.of(what, Cd.floor(p), line)

def after.term(r: Result<&2, &2, String, Tm.T<Nat>>, +what: U32, +line: String) -> String:
  match r:
    case Fail{e}:
      sec("refused", "the front end: " ++ e)
    case Done{+t}:
      sec("term", "size " ++ Nat.show(Ts.size(t)) ++ "\n" ++ Ts.show(t)) ++ after.expr(Cp.expr(t), t, what, line)

def after.load(+file: String, +what: U32, +line: String, r: Result<&1, &1, String, List<&2, Ld.Src>>) -> String:
  match r:
    case Fail{e}:
      sec("refused", "not read: " ++ e)
    case Done{srcs}:
      after.term(Ld.term(srcs, Ld.module.of(file)), what, line)

def text.of(r: Result<&1, &1, String, String>) -> String:
  match r:
    case Fail{e}:
      "not read: " ++ e
    case Done{s}:
      s

def run(+what: U32, +file: String, +line: String) -> IO(Unit):
  do IO<Unit>:
    s : Result<&1, &1, String, String> <- Tx.read_file(file)
    IO.write(sec("tel", text.of(s)))
    r : Result<&1, &1, String, List<&2, Ld.Src>> <- Ld.modules(file)
    IO.write(after.load(file, what, line, r))

def bot.part() -> String:
  sec("bot", "bot (adj/NoAdj.bend): PLeft of a gate\n" ++ flat(N.bot()))
    ++ sec("machine", "d       0\n" ++ machine.end(R.run.go(1000000n, C.at(N.bot(), S.Atom{})), "(none: bot.none)"))
    ++ sec("back", said(B.Back(N.bot())))

def usage() -> IO(Unit):
  do IO<Unit>:
    IO.print_err("usage: trip tiers FILE.tel [LINE] | trip upto FILE.tel | trip outside FILE.tel | trip bot")
    IO.exit(2)

def line.of(xs: List<String>) -> String:
  match xs:
    case Nil{}:
      "hi"
    case Con{l, rest}:
      l

def start.bot(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.write(bot.part())
    case False{}:
      usage()

def start.what(+cmd: String) -> U32:
  Bool.pick(U32, String.eq(cmd, "outside"), 2, Bool.pick(U32, String.eq(cmd, "upto"), 3, 1))

def start.file(+cmd: String, +file: String, more: List<String>) -> IO(Unit):
  run(start.what(cmd), file, line.of(more))

def start(+cmd: String, rest: List<String>) -> IO(Unit):
  match rest:
    case Nil{}:
      start.bot(String.eq(cmd, "bot"))
    case Con{+file, more}:
      start.file(cmd, file, more)

def go(args: List<String>) -> IO(Unit):
  match args:
    case Con{self, rest}:
      match rest:
        case Con{+cmd, more}:
          start(cmd, more)
        case Nil{}:
          usage()
    case Nil{}:
      usage()

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
