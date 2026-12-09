# tel-laws and regular Telomare: the laws of the functor between them.
#
# Laws is tel-laws' floor (Spec.bend's F, what the nine laws are said of).
# Core is regular Telomare's runnable core with its reference machine: the
# `bend` branch's own Core.bend and Reference.bend (closer/tel/, byte for
# byte), which port master's IR.Core and Eval.Reference. Cat.bend has the
# words: C.g is G : Laws -> Core; C.Ans(x, d, w) says x, run on d, answers
# w; B.back is F, the way back. PROOF.bend proves each law; a law that
# turns out false is reported, not reworded. README.md says what these
# laws do not say.

import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R
import ./Cat.bend as C
import ./Functor.bend as F
import ./Back.bend as B
import ./NoAdj.bend as N

# 0. The categories
# -----------------

# Laws: p is below q where q means what p means. Identity, composition.
law l.id:
  for p: S.F
  for d: S.D
  {S.mean(p, d) == S.mean(p, d) : S.D}

law l.comp:
  for -p: S.F
  for -q: S.F
  for -r: S.F
  for f: C.Le.l(p, q)
  for g: C.Le.l(q, r)
  for +d: S.D
  {S.mean(p, d) == S.mean(r, d) : S.D}

# Core: x is below y where y answers what x answers.
law c.id:
  for -x: Co.V
  for -d: S.D
  for -w: Co.V
  for a: C.Ans(x, d, w)
  C.Ans(x, d, w)

law c.comp:
  for -x: Co.V
  for -y: Co.V
  for -z: Co.V
  for f: C.Le.c(x, y)
  for g: C.Le.c(y, z)
  for +d: S.D
  for +w: Co.V
  for a: C.Ans(x, d, w)
  C.Ans(z, d, w)

# 1. The square: G keeps the meaning
# ----------------------------------

# From any point of a run: the machine, about to run G(f) on d with ks
# left to do, C.fuel(f, d, m) steps later is about to hand what f means on
# d to ks, with m steps left; and has counted C.cost.
law sim:
  for +ds: List<&2, S.Form>
  for f: S.Form
  for +d: S.D
  for +ks: List<&2, R.K>
  for +c: R.Cost
  for +m: Nat
  {R.run.go(C.fuel(ds, f, d, m), C.ev(ds, f, d, ks, c)) == R.run.go(m, C.rt(S.form(ds, f, d), ks, C.cost(ds, f, d, c))) : R.St}

# A whole run of G(f) on d ends, with what the floor says f means on d.
law square:
  for f: S.F
  for +d: S.D
  {R.run.go(C.Fuel(f, d, 1n), C.at(C.G(f), d)) == R.SDone{C.emb(S.mean(f, d)), C.Cost(f, d, R.cost.none())} : R.St}

# 2. G is a functor, and an embedding
# -----------------------------------

# The machine is a function of its state: two runs that end, end the same.
law det:
  for n: Nat
  for s: R.St
  for m: Nat
  for -w: Co.V
  for -c: R.Cost
  for -w2: Co.V
  for -c2: R.Cost
  for h1: {R.run.go(n, s) == R.SDone{w, c} : R.St}
  for h2: {R.run.go(m, s) == R.SDone{w2, c2} : R.St}
  {w == w2 : Co.V}

# Data goes into the core one to one.
law emb.inj:
  for a: S.D
  for b: S.D
  for +e: {C.emb(a) == C.emb(b) : Co.V}
  {a == b : S.D}

# G keeps the order.
law G.map:
  for +p: S.F
  for +q: S.F
  for h: C.Le.l(p, q)
  for +d: S.D
  for -w: Co.V
  for a: C.Ans(C.G(p), d, w)
  C.Ans(C.G(q), d, w)

# G brings the order back.
law G.reflect:
  for +p: S.F
  for +q: S.F
  for h: C.Le.c(C.G(p), C.G(q))
  for +d: S.D
  {S.mean(p, d) == S.mean(q, d) : S.D}

# 3. The way back
# ---------------

# F after G is the identity, on the nose.
law Back.G:
  for f: S.F
  {B.Back(C.G(f)) == Some{f} : Maybe<&2, S.F>}

# G is one to one on how a function is written.
law G.inj:
  for +p: S.F
  for +q: S.F
  for e: {C.G(p) == C.G(q) : Co.V}
  {p == q : S.F}

# 4. The adjunction on G's image: F -| G and G -| F, and the triangles
# --------------------------------------------------------------------

law FG.l:
  for +p: S.F
  for +f: S.F
  for h: C.Le.l(B.got(B.Back(C.G(p))), f)
  for +d: S.D
  for -w: Co.V
  for a: C.Ans(C.G(p), d, w)
  C.Ans(C.G(f), d, w)

law FG.r:
  for +p: S.F
  for +f: S.F
  for h: C.Le.c(C.G(p), C.G(f))
  for +d: S.D
  {S.mean(B.got(B.Back(C.G(p))), d) == S.mean(f, d) : S.D}

law GF.l:
  for +f: S.F
  for +p: S.F
  for h: C.Le.c(C.G(f), C.G(p))
  for +d: S.D
  {S.mean(f, d) == S.mean(B.got(B.Back(C.G(p))), d) : S.D}

law GF.r:
  for +f: S.F
  for +p: S.F
  for h: C.Le.l(f, B.got(B.Back(C.G(p))))
  for +d: S.D
  for -w: Co.V
  for a: C.Ans(C.G(f), d, w)
  C.Ans(C.G(p), d, w)

law tri.G:
  for +f: S.F
  {C.G(B.got(B.Back(C.G(f)))) == C.G(f) : Co.V}

law tri.F:
  for +f: S.F
  {B.Back(C.G(B.got(B.Back(C.G(f))))) == B.Back(C.G(f)) : Maybe<&2, S.F>}

# 5. No adjunction with the whole of Core
# ---------------------------------------

# A core term that answers nothing, on any input, in any number of steps.
law bot.none:
  for n: Nat
  for -d: S.D
  for -w: Co.V
  for -c: R.Cost
  for h: {R.run.go(n, C.at(N.bot(), d)) == R.SDone{w, c} : R.St}
  Empty

# It is below every term.
law bot.least:
  for -y: Co.V
  for -d: S.D
  for -w: Co.V
  for a: C.Ans(N.bot(), d, w)
  C.Ans(y, d, w)

# No right adjoint: its counit at bot would put some G(f) below bot.
law no.counit:
  for +f: S.F
  for h: C.Le.c(C.G(f), N.bot())
  Empty

# No left adjoint: bot is below G(Same) and G(Drop) (bot.least), so its
# image would be below Same and below Drop.
law no.unit:
  for -f: S.F
  for h1: C.Le.l(f, S.F{[], S.Same{}})
  for h2: C.Le.l(f, S.F{[], S.Drop{}})
  Empty
