# Borrow probe: v0's sem, with a later reader of the program at the top.
import Base
import ../../Spec.bend as S
import ../Telomare.bend as T

def sem(+f: T.Program, +d: S.D, c: S.D) -> S.D:
  match f:
    case T.Same{}:
      d
    case T.Drop{}:
      S.Atom{}
    case T.Both{p, q}:
      S.Pair{sem(p, d, S.Atom{}), sem(q, d, S.Atom{})}
    case T.Left{}:
      S.left(d)
    case T.Right{}:
      S.right(d)
    case T.Then{p, q}:
      sem(q, sem(p, d, S.Atom{}), S.Atom{})
    case T.If{t, b}:
      sem(b, d, sem(t, d, S.Atom{}))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          sem(q, d, S.Atom{})
        case S.Pair{x, y}:
          sem(p, d, S.Atom{})
    case T.Twice{p}:
      sem(p, sem(p, d, S.Atom{}), S.Atom{})

def done(r: S.D, f: T.Program) -> S.D:
  match f:
    case T.Same{}:
      r
    case T.Drop{}:
      r
    case T.Both{p, q}:
      r
    case T.Left{}:
      r
    case T.Right{}:
      r
    case T.Then{p, q}:
      r
    case T.If{t, b}:
      r
    case T.Br{p, q}:
      r
    case T.Twice{p}:
      r

def one(+p: T.Program, +d: S.D) -> S.D:
  done(sem(p, d, S.Atom{}), p)
