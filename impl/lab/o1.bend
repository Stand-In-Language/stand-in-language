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

def main() -> IO(Unit):
  IO.print(U32.show(len(ex(It{Then{Inc{}, Inc{}}}, 1000000n, Atom{}), 0)))
