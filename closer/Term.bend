import Base
import ./tel/Loc.bend as L
import ./tel/Term.bend as T

# Regular Telomare's lambda term (T.Term2: variables are de Bruijn indices),
# shown on one line. For reading what the front end hands closer.

def show.kind(k: T.LamKind) -> String:
  match k:
    case T.Open{}:
      ""
    case T.Closed{}:
      "!"
    case T.LetB{c}:
      "~"

def show(t: T.Term2()) -> String:
  match t:
    case T.TZero{loc}:
      "0"
    case T.TPair{loc, a, b}:
      "(" ++ show(a) ++ ", " ++ show(b) ++ ")"
    case T.TVar{loc, v}:
      "#" ++ Nat.show(v)
    case T.TApp{loc, f, x}:
      "(" ++ show(f) ++ " " ++ show(x) ++ ")"
    case T.TLam{loc, k, name, body}:
      "(\\" ++ show.kind(k) ++ name ++ " -> " ++ show(body) ++ ")"
    case T.TCheck{loc, kind, tc, c}:
      "check(" ++ show(tc) ++ " : " ++ show(c) ++ ")"
    case T.TIte{loc, i, th, e}:
      "(if " ++ show(i) ++ " then " ++ show(th) ++ " else " ++ show(e) ++ ")"
    case T.TLeft{loc, x}:
      "(left " ++ show(x) ++ ")"
    case T.TRight{loc, x}:
      "(right " ++ show(x) ++ ")"
    case T.TChurch{loc, n}:
      "$" ++ U32.show(n)
    case T.TRec{loc, a, b, c}:
      "{" ++ show(a) ++ ", " ++ show(b) ++ ", " ++ show(c) ++ "}"
    case T.TRep{loc}:
      "REP"

def size(t: T.Term2()) -> Nat:
  match t:
    case T.TPair{loc, a, b}:
      1n+Nat.add(size(a), size(b))
    case T.TApp{loc, f, x}:
      1n+Nat.add(size(f), size(x))
    case T.TLam{loc, k, name, body}:
      1n+size(body)
    case T.TCheck{loc, kind, tc, c}:
      1n+Nat.add(size(tc), size(c))
    case T.TIte{loc, i, th, e}:
      1n+Nat.add(size(i), Nat.add(size(th), size(e)))
    case T.TLeft{loc, x}:
      1n+size(x)
    case T.TRight{loc, x}:
      1n+size(x)
    case T.TRec{loc, a, b, c}:
      1n+Nat.add(size(a), Nat.add(size(b), size(c)))
    case _:
      1n
