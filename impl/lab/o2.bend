import Base

type D is Data:
  Atom{}
  Pair{+a: D, +b: D}

type C is Data:
  Inc{}
  It{+p: C}
  Then{+p: C, +q: C}

def ex(+f: C, +k: Nat, d: D) -> D:
  match f:
    case Inc{}:
      Pair{d, Atom{}}
    case It{p}:
      match k:
        case 0n:
          d
        case 1n+j:
          ex(f, j, ex(p, 0n, d))
    case Then{p, q}:
      ex(q, 0n, ex(p, 0n, d))

def len(d: D, acc: U32) -> U32:
  match d:
    case Atom{}:
      acc
    case Pair{a, b}:
      len(a, (acc + 1 : U32))

def size(+f: C) -> U32:
  match f:
    case Inc{}:
      1
    case It{p}:
      size(p)
    case Then{p, q}:
      (size(p) + size(q) : U32)

def top(+f: C, +n: Nat) -> U32:
  +r = len(ex(f, n, Atom{}), 0)
  (r + size(f) : U32)

def main() -> IO(Unit):
  IO.print(U32.show(top(It{Then{Inc{}, Inc{}}}, 1000000n)))
