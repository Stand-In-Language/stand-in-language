import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ./Cat.bend as C

# The way back from G's image: F, a partial map from core terms to floor
# functions, that reads a term G wrote. F(G(f)) is f (back.G, proved), so
# G loses nothing of a floor function, not even how it is written (G.inj).
# On G's image the two are inverse, on the nose: Laws and the image of G
# are the same category. F says None of a term G did not write; that it
# says Some only of ones G did write is tested (test/back.bend), not
# proved.

def both(a: Maybe<&2, S.F>, b: Maybe<&2, S.F>) -> Maybe<&2, S.F>:
  match a:
    case Some{p}:
      match b:
        case Some{q}:
          Some{S.Both{p, q}}
        case None{}:
          None{}
    case None{}:
      None{}

# q after p (the core holds the later one first).
def then(q: Maybe<&2, S.F>, p: Maybe<&2, S.F>) -> Maybe<&2, S.F>:
  match q:
    case Some{y}:
      match p:
        case Some{x}:
          Some{S.Then{x, y}}
        case None{}:
          None{}
    case None{}:
      None{}

def gate(t: Maybe<&2, S.F>, q: Maybe<&2, S.F>, p: Maybe<&2, S.F>) -> Maybe<&2, S.F>:
  match t:
    case Some{x}:
      match q:
        case Some{z}:
          match p:
            case Some{y}:
              Some{S.If{x, y, z}}
            case None{}:
              None{}
        case None{}:
          None{}
    case None{}:
      None{}

def twice(p: Maybe<&2, S.F>) -> Maybe<&2, S.F>:
  match p:
    case Some{x}:
      Some{S.Twice{x}}
    case None{}:
      None{}

def back(x: Co.V) -> Maybe<&2, S.F>:
  match x:
    case Co.VEnv{}:
      Some{S.Same{}}
    case Co.VZero{}:
      Some{S.Drop{}}
    case Co.VPair{a, b}:
      both(back(a), back(b))
    case Co.VLeft{Co.VEnv{}}:
      Some{S.Left{}}
    case Co.VRight{Co.VEnv{}}:
      Some{S.Right{}}
    case Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, t}}, Co.VPair{q, p}}}:
      gate(back(t), back(q), back(p))
    case Co.VSetEnv{Co.VPair{Co.VDefer{1, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VEnv{}}}}}}}, Co.VPair{Co.VDefer{0, p}, Co.VEnv{}}}}:
      twice(back(p))
    case Co.VSetEnv{Co.VPair{Co.VDefer{0, q}, p}}:
      then(back(q), back(p))
    case _:
      None{}

# F after G is the identity, on the nose.
def back.G(f: S.F) -> {back(C.g(f)) == Some{f} : Maybe<&2, S.F>}:
  match f:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Both{p, q}:
      %Equal.sym(Maybe<&2, S.F>, back(C.g(p)), Some{p}, back.G(p)) : {both(_, back(C.g(q))) == Some{S.Both{p, q}} : Maybe<&2, S.F>}
      %Equal.sym(Maybe<&2, S.F>, back(C.g(q)), Some{q}, back.G(q)) : {both(Some{p}, _) == Some{S.Both{p, q}} : Maybe<&2, S.F>}
      {==}
    case S.Left{}:
      {==}
    case S.Right{}:
      {==}
    case S.Then{p, q}:
      %Equal.sym(Maybe<&2, S.F>, back(C.g(q)), Some{q}, back.G(q)) : {then(_, back(C.g(p))) == Some{S.Then{p, q}} : Maybe<&2, S.F>}
      %Equal.sym(Maybe<&2, S.F>, back(C.g(p)), Some{p}, back.G(p)) : {then(Some{q}, _) == Some{S.Then{p, q}} : Maybe<&2, S.F>}
      {==}
    case S.If{t, p, q}:
      %Equal.sym(Maybe<&2, S.F>, back(C.g(t)), Some{t}, back.G(t)) : {gate(_, back(C.g(q)), back(C.g(p))) == Some{S.If{t, p, q}} : Maybe<&2, S.F>}
      %Equal.sym(Maybe<&2, S.F>, back(C.g(q)), Some{q}, back.G(q)) : {gate(Some{t}, _, back(C.g(p))) == Some{S.If{t, p, q}} : Maybe<&2, S.F>}
      %Equal.sym(Maybe<&2, S.F>, back(C.g(p)), Some{p}, back.G(p)) : {gate(Some{t}, Some{q}, _) == Some{S.If{t, p, q}} : Maybe<&2, S.F>}
      {==}
    case S.Twice{p}:
      %Equal.sym(Maybe<&2, S.F>, back(C.g(p)), Some{p}, back.G(p)) : {twice(_) == Some{S.Twice{p}} : Maybe<&2, S.F>}
      {==}

def got(m: Maybe<&2, S.F>) -> S.F:
  match m:
    case Some{f}:
      f
    case None{}:
      S.Same{}

# G is one to one: two floor functions G writes the same are the same.
def G.inj(+p: S.F, +q: S.F, e: {C.g(p) == C.g(q) : Co.V}) -> {p == q : S.F}:
  Equal.trans(S.F, p, got(back(C.g(q))), q,
    Equal.trans(S.F, p, got(back(C.g(p))), got(back(C.g(q))),
      Equal.sym(S.F, got(back(C.g(p))), p, Equal.cong(Maybe<&2, S.F>, S.F, m => got(m), back(C.g(p)), Some{p}, back.G(p))),
      Equal.cong(Co.V, S.F, x => got(back(x)), C.g(p), C.g(q), e)),
    Equal.cong(Maybe<&2, S.F>, S.F, m => got(m), back(C.g(q)), Some{q}, back.G(q)))

# On the image the two are inverse: where F reads f from G(f) (it does:
# back.G), G(F's answer) is the term read. The triangle G F G = G, as an
# equality of objects.
def tri.G(+f: S.F) -> {C.g(got(back(C.g(f)))) == C.g(f) : Co.V}:
  Equal.cong(Maybe<&2, S.F>, Co.V, m => C.g(got(m)), back(C.g(f)), Some{f}, back.G(f))

# And F G F = F on the image: F(G(F(G(f)))) is F(G(f)).
def tri.F(+f: S.F) -> {back(C.g(got(back(C.g(f))))) == back(C.g(f)) : Maybe<&2, S.F>}:
  Equal.cong(Co.V, Maybe<&2, S.F>, x => back(x), C.g(got(back(C.g(f)))), C.g(f), tri.G(f))
