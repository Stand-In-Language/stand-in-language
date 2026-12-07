import Base
import ../Spec.bend as S
import ../closer/tel/Core.bend as Co
import ./Cat.bend as C

# The way back from G's image: F, a partial map from core terms to floor
# functions, that reads a term G wrote. F(G(f)) is f (Back.G, proved), so
# G loses nothing of a floor function, not even how it is written (G.inj):
# its definitions, and each call as a call. On G's image the two are
# inverse, on the nose: Laws and the image of G are the same category. F
# says None of a term G did not write; that it says Some only of ones G
# did write is tested (test/back.bend), not proved.

def both(a: Maybe<&2, S.Form>, b: Maybe<&2, S.Form>) -> Maybe<&2, S.Form>:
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
def then(q: Maybe<&2, S.Form>, p: Maybe<&2, S.Form>) -> Maybe<&2, S.Form>:
  match q:
    case Some{y}:
      match p:
        case Some{x}:
          Some{S.Then{x, y}}
        case None{}:
          None{}
    case None{}:
      None{}

def gate(t: Maybe<&2, S.Form>, q: Maybe<&2, S.Form>, p: Maybe<&2, S.Form>) -> Maybe<&2, S.Form>:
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

def twice(p: Maybe<&2, S.Form>) -> Maybe<&2, S.Form>:
  match p:
    case Some{x}:
      Some{S.Twice{x}}
    case None{}:
      None{}

# The call after the one read.
def next(p: Maybe<&2, S.Form>) -> Maybe<&2, S.Form>:
  match p:
    case Some{x}:
      match x:
        case S.Call{k}:
          Some{S.Call{1n+k}}
        case _:
          None{}
    case None{}:
      None{}

def back(x: Co.V) -> Maybe<&2, S.Form>:
  match x:
    case Co.VLeft{Co.VEnv{}}:
      Some{S.Same{}}
    case Co.VZero{}:
      Some{S.Drop{}}
    case Co.VPair{a, b}:
      both(back(a), back(b))
    case Co.VLeft{Co.VLeft{Co.VEnv{}}}:
      Some{S.Left{}}
    case Co.VRight{Co.VLeft{Co.VEnv{}}}:
      Some{S.Right{}}
    case Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, t}}, Co.VPair{q, p}}}:
      gate(back(t), back(q), back(p))
    case Co.VSetEnv{Co.VPair{Co.VDefer{1, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VPair{Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VEnv{}}}}, Co.VRight{Co.VRight{Co.VEnv{}}}}}}}, Co.VPair{Co.VDefer{0, p}, Co.VEnv{}}}}:
      twice(back(p))
    case Co.VSetEnv{Co.VPair{Co.VDefer{0, q}, Co.VPair{p, Co.VRight{Co.VEnv{}}}}}:
      then(back(q), back(p))
    case Co.VSetEnv{Co.VPair{Co.VDefer{2, Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, Co.VRight{Co.VEnv{}}}}, Co.VPair{Co.VZero{}, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VRight{Co.VEnv{}}}, Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VRight{Co.VEnv{}}}}}}}}}}, Co.VEnv{}}}:
      Some{S.Call{0n}}
    case Co.VSetEnv{Co.VPair{Co.VDefer{3, y}, Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VRight{Co.VEnv{}}}}}}:
      next(back(y))
    case _:
      None{}

def cons(h: Maybe<&2, S.Form>, rest: Maybe<&2, List<&2, S.Form>>) -> Maybe<&2, List<&2, S.Form>>:
  match h:
    case Some{x}:
      match rest:
        case Some{xs}:
          Some{x <> xs}
        case None{}:
          None{}
    case None{}:
      None{}

# The definitions read back.
def back.defs(x: Co.V) -> Maybe<&2, List<&2, S.Form>>:
  match x:
    case Co.VZero{}:
      Some{[]}
    case Co.VPair{Co.VDefer{0, h}, rest}:
      cons(back(h), back.defs(rest))
    case _:
      None{}

def book(ds: Maybe<&2, List<&2, S.Form>>, body: Maybe<&2, S.Form>) -> Maybe<&2, S.F>:
  match ds:
    case Some{xs}:
      match body:
        case Some{b}:
          Some{S.F{xs, b}}
        case None{}:
          None{}
    case None{}:
      None{}

# F: a function read back.
def Back(x: Co.V) -> Maybe<&2, S.F>:
  match x:
    case Co.VSetEnv{Co.VPair{Co.VDefer{0, b}, Co.VPair{Co.VEnv{}, e}}}:
      book(back.defs(e), back(b))
    case _:
      None{}

# A call is read back as the call it is.
def back.call(n: Nat) -> {back(C.gcall(n)) == Some{S.Call{n}} : Maybe<&2, S.Form>}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      %Equal.sym(Maybe<&2, S.Form>, back(C.gcall(k)), Some{S.Call{k}}, back.call(k)) : {next(_) == Some{S.Call{1n+k}} : Maybe<&2, S.Form>}
      {==}

# A form is read back as itself.
def back.g(f: S.Form) -> {back(C.g(f)) == Some{f} : Maybe<&2, S.Form>}:
  match f:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Both{p, q}:
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(p)), Some{p}, back.g(p)) : {both(_, back(C.g(q))) == Some{S.Both{p, q}} : Maybe<&2, S.Form>}
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(q)), Some{q}, back.g(q)) : {both(Some{p}, _) == Some{S.Both{p, q}} : Maybe<&2, S.Form>}
      {==}
    case S.Left{}:
      {==}
    case S.Right{}:
      {==}
    case S.Then{p, q}:
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(q)), Some{q}, back.g(q)) : {then(_, back(C.g(p))) == Some{S.Then{p, q}} : Maybe<&2, S.Form>}
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(p)), Some{p}, back.g(p)) : {then(Some{q}, _) == Some{S.Then{p, q}} : Maybe<&2, S.Form>}
      {==}
    case S.If{t, p, q}:
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(t)), Some{t}, back.g(t)) : {gate(_, back(C.g(q)), back(C.g(p))) == Some{S.If{t, p, q}} : Maybe<&2, S.Form>}
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(q)), Some{q}, back.g(q)) : {gate(Some{t}, _, back(C.g(p))) == Some{S.If{t, p, q}} : Maybe<&2, S.Form>}
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(p)), Some{p}, back.g(p)) : {gate(Some{t}, Some{q}, _) == Some{S.If{t, p, q}} : Maybe<&2, S.Form>}
      {==}
    case S.Twice{p}:
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(p)), Some{p}, back.g(p)) : {twice(_) == Some{S.Twice{p}} : Maybe<&2, S.Form>}
      {==}
    case S.Call{n}:
      back.call(n)

# The definitions are read back as themselves.
def back.genv(ds: List<&2, S.Form>) -> {back.defs(C.genv(ds)) == Some{ds} : Maybe<&2, List<&2, S.Form>>}:
  match ds:
    case Nil{}:
      {==}
    case Con{h, rest}:
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(h)), Some{h}, back.g(h)) : {cons(_, back.defs(C.genv(rest))) == Some{h <> rest} : Maybe<&2, List<&2, S.Form>>}
      %Equal.sym(Maybe<&2, List<&2, S.Form>>, back.defs(C.genv(rest)), Some{rest}, back.genv(rest)) : {cons(Some{h}, _) == Some{h <> rest} : Maybe<&2, List<&2, S.Form>>}
      {==}

# F after G is the identity, on the nose.
def Back.G(f: S.F) -> {Back(C.G(f)) == Some{f} : Maybe<&2, S.F>}:
  match f:
    case S.F{ds, body}:
      %Equal.sym(Maybe<&2, List<&2, S.Form>>, back.defs(C.genv(ds)), Some{ds}, back.genv(ds)) : {book(_, back(C.g(body))) == Some{S.F{ds, body}} : Maybe<&2, S.F>}
      %Equal.sym(Maybe<&2, S.Form>, back(C.g(body)), Some{body}, back.g(body)) : {book(Some{ds}, _) == Some{S.F{ds, body}} : Maybe<&2, S.F>}
      {==}

def got(m: Maybe<&2, S.F>) -> S.F:
  match m:
    case Some{f}:
      f
    case None{}:
      S.F{[], S.Same{}}

# G is one to one: two floor functions G writes the same are the same.
def G.inj(+p: S.F, +q: S.F, e: {C.G(p) == C.G(q) : Co.V}) -> {p == q : S.F}:
  Equal.trans(S.F, p, got(Back(C.G(q))), q,
    Equal.trans(S.F, p, got(Back(C.G(p))), got(Back(C.G(q))),
      Equal.sym(S.F, got(Back(C.G(p))), p, Equal.cong(Maybe<&2, S.F>, S.F, m => got(m), Back(C.G(p)), Some{p}, Back.G(p))),
      Equal.cong(Co.V, S.F, x => got(Back(x)), C.G(p), C.G(q), e)),
    Equal.cong(Maybe<&2, S.F>, S.F, m => got(m), Back(C.G(q)), Some{q}, Back.G(q)))

# On the image the two are inverse: where F reads f from G(f) (it does:
# Back.G), G(F's answer) is the term read. The triangle G F G = G, as an
# equality of objects.
def tri.G(+f: S.F) -> {C.G(got(Back(C.G(f)))) == C.G(f) : Co.V}:
  Equal.cong(Maybe<&2, S.F>, Co.V, m => C.G(got(m)), Back(C.G(f)), Some{f}, Back.G(f))

# And F G F = F on the image: F(G(F(G(f)))) is F(G(f)).
def tri.F(+f: S.F) -> {Back(C.G(got(Back(C.G(f))))) == Back(C.G(f)) : Maybe<&2, S.F>}:
  Equal.cong(Co.V, Maybe<&2, S.F>, x => Back(x), C.G(got(Back(C.G(f)))), C.G(f), tri.G(f))
