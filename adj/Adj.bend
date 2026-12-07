import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ./Cat.bend as C
import ./Functor.bend as F
import ./Back.bend as B

# The adjunction that does hold: between Laws and G's image in Core (the
# terms G writes, with Core's order). F is Back.bend's reading back; on
# the image it is total, and F(G(p)) is p. There F is left adjoint to G
# (FG.l, FG.r) and right adjoint to it (GF.l, GF.r): an arrow one side is
# an arrow the other side, each way. Unit and counit are identities
# (F G = 1 on Laws by Back.back.G; G F = 1 on the image by Back.tri.G),
# and the triangles are Back.tri.G and Back.tri.F, equalities of objects.
# So Laws and the image are equivalent: what tel-laws can say, regular
# Telomare's core says, with the same meaning and nothing added.
#
# An object of the image is written G(p). Each law is said at one input d
# (and one answer w), since Bend calls a hypothesis that is a function
# once.

# F(G(p)) is p.
def unF(+p: S.F) -> {B.got(B.back(C.g(p))) == p : S.F}:
  Equal.cong(Maybe<&2, S.F>, S.F, m => B.got(m), B.back(C.g(p)), Some{p}, B.back.G(p))

# F -| G: an arrow F(x) -> f in Laws is an arrow x -> G(f) in Core.
def FG.l(+p: S.F, +f: S.F, h: C.Le.l(B.got(B.back(C.g(p))), f), +d: S.D, -w: Co.V, a: C.Ans(C.g(p), d, w)) -> C.Ans(C.g(f), d, w):
  F.G.map(p, f, (%unF(p) : C.Le.l(_, f); h), d, w, a)

def FG.r(+p: S.F, +f: S.F, h: C.Le.c(C.g(p), C.g(f)), +d: S.D) -> {S.mean(B.got(B.back(C.g(p))), d) == S.mean(f, d) : S.D}:
  %Equal.sym(S.F, B.got(B.back(C.g(p))), p, unF(p)) : {S.mean(_, d) == S.mean(f, d) : S.D}
  F.G.reflect(p, f, h, d)

# G -| F: an arrow G(f) -> x in Core is an arrow f -> F(x) in Laws.
def GF.l(+f: S.F, +p: S.F, h: C.Le.c(C.g(f), C.g(p)), +d: S.D) -> {S.mean(f, d) == S.mean(B.got(B.back(C.g(p))), d) : S.D}:
  %Equal.sym(S.F, B.got(B.back(C.g(p))), p, unF(p)) : {S.mean(f, d) == S.mean(_, d) : S.D}
  F.G.reflect(f, p, h, d)

def GF.r(+f: S.F, +p: S.F, h: C.Le.l(f, B.got(B.back(C.g(p)))), +d: S.D, -w: Co.V, a: C.Ans(C.g(f), d, w)) -> C.Ans(C.g(p), d, w):
  F.G.map(f, p, (%unF(p) : C.Le.l(f, _); h), d, w, a)
