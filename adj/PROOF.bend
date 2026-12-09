# The proofs of adj/LAWS.bend, one def for each law. The work is in the
# modules; each def here hands its law to the lemma that proves it.
#
#   bend adj/PROOF.bend --verdict        (adj/check.sh checks every module)

import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ../closer/tel/Reference.bend as R
import ./Cat.bend as C
import ./Square.bend as Q
import ./Functor.bend as F
import ./Back.bend as B
import ./Adj.bend as J
import ./NoAdj.bend as N
import ./LAWS.bend as A

def A.l.id(p, d):
  {==}

def A.l.comp(p, q, r, f, g, d):
  Equal.trans(S.D, S.mean(p, d), S.mean(q, d), S.mean(r, d), f(d), g(d))

def A.c.id(x, d, w, a):
  a

def A.c.comp(x, y, z, f, g, d, w, a):
  g(d, w, f(d, w, a))

def A.sim(ds, f, d, ks, c, m):
  Q.sim(ds, f, d, ks, c, m)

def A.square(f, d):
  Q.square(f, d)

def A.det(n, s, m, w, c, w2, c2, h1, h2):
  F.det(n, s, m, w, c, w2, c2, h1, h2)

def A.emb.inj(a, b, e):
  F.emb.inj(a, b, e)

def A.G.map(p, q, h, d, w, a):
  F.G.map(p, q, h, d, w, a)

def A.G.reflect(p, q, h, d):
  F.G.reflect(p, q, h, d)

def A.Back.G(f):
  B.Back.G(f)

def A.G.inj(p, q, e):
  B.G.inj(p, q, e)

def A.FG.l(p, f, h, d, w, a):
  J.FG.l(p, f, h, d, w, a)

def A.FG.r(p, f, h, d):
  J.FG.r(p, f, h, d)

def A.GF.l(f, p, h, d):
  J.GF.l(f, p, h, d)

def A.GF.r(f, p, h, d, w, a):
  J.GF.r(f, p, h, d, w, a)

def A.tri.G(f):
  B.tri.G(f)

def A.tri.F(f):
  B.tri.F(f)

def A.bot.none(n, d, w, c, h):
  N.bot.none(n, d, w, c, h)

def A.bot.least(y, d, w, a):
  N.bot.least(y, d, w, a)

def A.no.counit(f, h):
  N.no.counit(f, h)

def A.no.unit(f, h1, h2):
  N.no.unit(f, h1, h2)
