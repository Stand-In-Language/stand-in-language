import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R
import ./Cat.bend as C
import ./Square.bend as Q
import ./Functor.bend as F

# Where the adjunction is not: between Laws and the whole of Core, G has no
# adjoint, on either side.
#
# Core has a term that answers nothing (bot: the machine breaks on it,
# whatever its input; an abort, or a recursion that is not sized and never
# ends, are others). It is below every term (bot.least). Laws has no such
# object: every floor function answers every input, so "below" in Laws is
# "means the same".
#
#   no right adjoint  F with G -| F would have a counit G(F(x)) <= x at
#                     every x. At bot: G of some floor function below a
#                     term that answers nothing. No floor function is
#                     (no.counit).
#   no left adjoint   F with F -| G would give F(x) <= f wherever
#                     x <= G(f). bot is below G(f) for every f, so F(bot)
#                     would mean what every floor function means, Same and
#                     Drop among them. Nothing does (no.unit).
#
# So an adjoint of G lives only on a part of Core with no such term: one
# where every program answers every input. That part is what regular
# Telomare's sizing is for; G's own image is one (Back.bend).

# Left of a gate: the machine breaks (a projection of what is not a pair).
def bot() -> Co.V:
  Co.VLeft{Co.VGate{}}

# bot answers nothing: no run of it, of any length, ends with a value.
def bot.none(n: Nat, -d: S.D, -w: Co.V, -c: R.Cost, h: {R.run.go(n, C.at(bot(), d)) == R.SDone{w, c} : R.St}) -> Empty:
  match n:
    case 0n:
      %h : F.Not.done(_)
      Unit{}
    case 1n+0n:
      %h : F.Not.done(_)
      Unit{}
    case 1n+1n+0n:
      %h : F.Not.done(_)
      Unit{}
    case 1n+1n+1n+0n:
      %h : F.Not.done(_)
      Unit{}
    case 1n+1n+1n+1n+k:
      %h : F.Not.done(_)
      Unit{}

def none.at(-d: S.D, -w: Co.V, a: C.Ans(bot(), d, w)) -> Empty:
  (n, r) = a
  (c, h) = r
  bot.none(n, d, w, c, h)

# bot is below every term.
def bot.least(-y: Co.V, -d: S.D, -w: Co.V, a: C.Ans(bot(), d, w)) -> C.Ans(y, d, w):
  Empty.absurd(C.Ans(y, d, w), none.at(d, w, a))

# No floor function's image is below bot.
def no.counit(+f: S.F, h: C.Le.c(C.G(f), bot())) -> Empty:
  none.at(S.Atom{}, C.emb(S.mean(f, S.Atom{})), h(S.Atom{}, C.emb(S.mean(f, S.Atom{})), F.does(f, S.Atom{})))

def Is.atom(d: S.D) -> Type:
  match d:
    case S.Atom{}:
      Unit
    case S.Pair{a, b}:
      Empty

# No floor function means both what Same means and what Drop means.
def no.unit(-f: S.F, h1: C.Le.l(f, S.F{[], S.Same{}}), h2: C.Le.l(f, S.F{[], S.Drop{}})) -> Empty:
  %Equal.trans(S.D, S.Atom{}, S.mean(f, S.Pair{S.Atom{}, S.Atom{}}), S.Pair{S.Atom{}, S.Atom{}},
    Equal.sym(S.D, S.mean(f, S.Pair{S.Atom{}, S.Atom{}}), S.Atom{}, h2(S.Pair{S.Atom{}, S.Atom{}})),
    h1(S.Pair{S.Atom{}, S.Atom{}})) : Is.atom(_)
  Unit{}
