# Fuzz cases for the command: random programs in Telomare text, an input,
# and the answer the floor gives (S.mean), shown by Lang's show.
#   fuzz SEED COUNT   prints COUNT cases, three lines each: P, I, E
import Base
import ../../../Spec.bend as S
import ../../Lang.bend as L

type QG is Data:
  QS{}
  QD{}
  QL{}
  QR{}
  QB{+p: QG, +q: QG}
  QT{+p: QG, +q: QG}
  QSq{+p: QG, +q: QG}
  QI{+t: QG, +p: QG, +q: QG}
  QW{+p: QG}
  QP{+p: QG, +k: Nat}
  QM{+p: QG, +n: Nat}
  QN{+n: Nat}
  QLs{+p: QG, +q: QG}

def tw(n: Nat, +f: S.F) -> S.F:
  match n:
    case 0n:
      f
    case 1n+p:
      S.Twice{tw(p, f)}

def rep(n: Nat, +f: S.F) -> S.F:
  match n:
    case 0n:
      S.Same{}
    case 1n+0n:
      f
    case 1n+p:
      S.Then{f, rep(p, f)}

def num(n: Nat) -> S.F:
  match n:
    case 0n:
      S.Drop{}
    case 1n+p:
      S.Both{num(p), S.Drop{}}

def fl(g: QG) -> S.F:
  match g:
    case QS{}:
      S.Same{}
    case QD{}:
      S.Drop{}
    case QL{}:
      S.Left{}
    case QR{}:
      S.Right{}
    case QB{p, q}:
      S.Both{fl(p), fl(q)}
    case QT{p, q}:
      S.Then{fl(p), fl(q)}
    case QSq{p, q}:
      S.Then{fl(p), fl(q)}
    case QI{t, p, q}:
      S.If{fl(t), fl(p), fl(q)}
    case QW{p}:
      S.Twice{fl(p)}
    case QP{p, k}:
      tw(k, fl(p))
    case QM{p, n}:
      rep(n, fl(p))
    case QN{n}:
      num(n)
    case QLs{p, q}:
      S.Both{fl(p), S.Both{fl(q), S.Drop{}}}

def pr(g: QG) -> String:
  match g:
    case QS{}:
      "same"
    case QD{}:
      "drop"
    case QL{}:
      "left"
    case QR{}:
      "right"
    case QB{p, q}:
      "(" ++ pr(p) ++ ", " ++ pr(q) ++ ")"
    case QT{p, q}:
      "(" ++ pr(p) ++ " " ++ pr(q) ++ ")"
    case QSq{p, q}:
      "(" ++ pr(p) ++ " ; " ++ pr(q) ++ ")"
    case QI{t, p, q}:
      "if(" ++ pr(t) ++ ", " ++ pr(p) ++ ", " ++ pr(q) ++ ")"
    case QW{p}:
      "twice(" ++ pr(p) ++ ")"
    case QP{p, k}:
      "(" ++ pr(p) ++ " ^ " ++ Nat.show(k) ++ ")"
    case QM{p, n}:
      "(" ++ pr(p) ++ " * " ++ Nat.show(n) ++ ")"
    case QN{n}:
      Nat.show(n)
    case QLs{p, q}:
      "[" ++ pr(p) ++ ", " ++ pr(q) ++ "]"

def nx(+s: U32) -> U32:
  +a = (s .^. (s << 13n) : U32)
  +b = (a .^. (a >> 17n) : U32)
  (b .^. (b << 5n) : U32)

type GR2 is Data:
  GR2{+g: QG, +s: U32}

def gleaf_k(c: Nat, +s: U32) -> GR2:
  match c:
    case 0n:
      GR2{QS{}, nx(s)}
    case 1n:
      GR2{QD{}, nx(s)}
    case 2n:
      GR2{QL{}, nx(s)}
    case 3n:
      GR2{QR{}, nx(s)}
    case _:
      GR2{QN{U32.to_nat((nx(s) % 4 : U32))}, nx(nx(s))}

def gleaf(+s: U32) -> GR2:
  gleaf_k(U32.to_nat((s % 5 : U32)), s)

def gget(a: GR2) -> QG:
  match a:
    case GR2{g, s}:
      g

def gseed(a: GR2) -> U32:
  match a:
    case GR2{g, s}:
      s

def g1(k: Nat, +a: GR2) -> GR2:
  match k:
    case 0n:
      GR2{QW{gget(a)}, gseed(a)}
    case 1n:
      GR2{QP{gget(a), U32.to_nat((gseed(a) % 3 : U32))}, nx(gseed(a))}
    case _:
      GR2{QM{gget(a), U32.to_nat((gseed(a) % 5 : U32))}, nx(gseed(a))}

def g2(k: Nat, +a: GR2, b: QG) -> GR2:
  match k:
    case 0n:
      GR2{QB{gget(a), b}, gseed(a)}
    case 1n:
      GR2{QT{gget(a), b}, gseed(a)}
    case 2n:
      GR2{QSq{gget(a), b}, gseed(a)}
    case _:
      GR2{QLs{gget(a), b}, gseed(a)}

def ch(s: U32) -> Nat:
  U32.to_nat((s % 12 : U32))

def gen(d: Nat, c: Nat, +tw: Nat, +s: U32) -> GR2:
  match d:
    case 0n:
      gleaf(s)
    case 1n+(+p):
      match c:
        case 0n:
          gleaf(s)
        case 1n:
          gleaf(s)
        case 2n:
          +a = gen(p, ch(nx(s)), tw, nx(s))
          +b = gen(p, ch(gseed(a)), tw, gseed(a))
          g2(0n, b, gget(a))
        case 3n:
          +a = gen(p, ch(nx(s)), tw, nx(s))
          +b = gen(p, ch(gseed(a)), tw, gseed(a))
          g2(0n, b, gget(a))
        case 4n:
          +a = gen(p, ch(nx(s)), tw, nx(s))
          +b = gen(p, ch(gseed(a)), tw, gseed(a))
          g2(1n, b, gget(a))
        case 5n:
          +a = gen(p, ch(nx(s)), tw, nx(s))
          +b = gen(p, ch(gseed(a)), tw, gseed(a))
          g2(2n, b, gget(a))
        case 6n:
          +a = gen(p, ch(nx(s)), tw, nx(s))
          +b = gen(p, ch(gseed(a)), tw, gseed(a))
          g2(3n, b, gget(a))
        case 7n:
          +a = gen(p, ch(nx(s)), tw, nx(s))
          +b = gen(p, ch(gseed(a)), tw, gseed(a))
          +e = gen(p, ch(gseed(b)), tw, gseed(b))
          GR2{QI{gget(a), gget(b), gget(e)}, gseed(e)}
        case 8n:
          +a = gen(p, ch(nx(s)), tw, nx(s))
          +b = gen(p, ch(gseed(a)), tw, gseed(a))
          +e = gen(p, ch(gseed(b)), tw, gseed(b))
          GR2{QI{gget(a), gget(b), gget(e)}, gseed(e)}
        case 9n:
          match tw:
            case 0n:
              gleaf(s)
            case 1n+t:
              g1(0n, gen(p, ch(nx(s)), t, nx(s)))
        case 10n:
          match tw:
            case 0n:
              gleaf(s)
            case 1n+t:
              g1(1n, gen(p, ch(nx(s)), t, nx(s)))
        case _:
          match tw:
            case 0n:
              gleaf(s)
            case 1n+t:
              g1(2n, gen(p, ch(nx(s)), t, nx(s)))

type DR is Data:
  DR{+d: S.D, +s: U32}

def dget(a: DR) -> S.D:
  match a:
    case DR{d, s}:
      d

def dseed(a: DR) -> U32:
  match a:
    case DR{d, s}:
      s

def gdat(d: Nat, +s: U32, c: Nat) -> DR:
  match d:
    case 0n:
      DR{S.Atom{}, nx(s)}
    case 1n+(+p):
      match c:
        case 0n:
          DR{S.Atom{}, nx(s)}
        case _:
          +a = gdat(p, nx(s), U32.to_nat((nx(s) % 3 : U32)))
          +b = gdat(p, dseed(a), U32.to_nat((dseed(a) % 3 : U32)))
          DR{S.Pair{dget(a), dget(b)}, dseed(b)}

def pd(d: S.D) -> String:
  match d:
    case S.Atom{}:
      "0"
    case S.Pair{a, b}:
      "(" ++ pd(a) ++ ", " ++ pd(b) ++ ")"

# the size, up to a cap (an answer can be a huge tree)
def small(d: S.D, n: Nat) -> Nat:
  match d:
    case S.Atom{}:
      n
    case S.Pair{a, b}:
      match n:
        case 0n:
          0n
        case 1n+p:
          small(b, small(a, p))

def emit(k: Nat, +g: QG, +x: S.D, +y: S.D) -> IO(Unit):
  match k:
    case 0n:
      IO.pure(Unit, Unit{})
    case _:
      do IO<Unit>:
        IO.print("P " ++ pr(g))
        IO.print("I " ++ pd(x))
        IO.print("E " ++ L.show(y))

def case_out(+g: QG, +x: S.D) -> IO(Unit):
  +y = S.mean(fl(g), x)
  emit(small(y, 2000n), g, x, y)

def cases(n: Nat, +s: U32) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      +a = gen(5n, ch(s), 3n, s)
      +b = gdat(5n, gseed(a), 1n)
      do IO<Unit>:
        case_out(gget(a), dget(b))
        cases(p, dseed(b))

def nat_or(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      n
    case None{}:
      1n

def nat_of(s: String) -> Nat:
  nat_or(Nat.read(s))

def run_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{self, Con{seed, Con{count, rest}}}:
      cases(nat_of(count), (U32.from_nat(nat_of(seed)) .|. 1 : U32))
    case _:
      IO.print("usage: fuzz SEED COUNT")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run_args(args)
