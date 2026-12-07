import Base
import ../../Spec.bend as S

# Floor functions and data made from a seed, for the measured squares
# (cases.bend, back.bend). A linear congruential generator; nothing of the
# hidden judge's programs is here.

def step(s: U32) -> U32:
  (s * 1664525 + 1013904223 : U32)

# A number below n, from the seed's high bits.
def below(s: U32, n: U32) -> U32:
  U32.mod(U32.shrn(s, 16n), n)

# A floor function, the seed after it, and how deep its Twices nest.
type GF is Data:
  GF{+f: S.F, +s: U32, +tw: Nat}

def gf.f(g: GF) -> S.F:
  match g:
    case GF{f, s, tw}:
      f

def gf.s(g: GF) -> U32:
  match g:
    case GF{f, s, tw}:
      s

def gf.tw(g: GF) -> Nat:
  match g:
    case GF{f, s, tw}:
      tw

def leaf(k: U32) -> S.F:
  match k:
    case 0:
      S.Same{}
    case 1:
      S.Drop{}
    case 2:
      S.Left{}
    case _:
      S.Right{}

# Twice, no more than two deep (three would square a datum 256 times).
def twice(ok: Bool, +a: GF, +b: GF, +s: U32) -> GF:
  match ok:
    case True{}:
      GF{S.Twice{gf.f(a)}, s, 1n+gf.tw(a)}
    case False{}:
      GF{S.Then{gf.f(a), gf.f(b)}, s, Nat.max(gf.tw(a), gf.tw(b))}

# One form over three parts already made.
def build(k: U32, +a: GF, +b: GF, +c: GF) -> GF:
  match k:
    case 0:
      GF{S.Both{gf.f(a), gf.f(b)}, gf.s(c), Nat.max(gf.tw(a), gf.tw(b))}
    case 1:
      GF{S.Both{gf.f(b), gf.f(c)}, gf.s(c), Nat.max(gf.tw(b), gf.tw(c))}
    case 2:
      GF{S.Then{gf.f(a), gf.f(b)}, gf.s(c), Nat.max(gf.tw(a), gf.tw(b))}
    case 3:
      GF{S.Then{gf.f(c), gf.f(a)}, gf.s(c), Nat.max(gf.tw(a), gf.tw(c))}
    case 4:
      GF{S.If{gf.f(a), gf.f(b), gf.f(c)}, gf.s(c), Nat.max(gf.tw(a), Nat.max(gf.tw(b), gf.tw(c)))}
    case 5:
      twice(Nat.is_lt(gf.tw(a), 2n), a, b, gf.s(c))
    case _:
      GF{leaf(below(gf.s(c), 4)), gf.s(c), 0n}

def gen(fuel: Nat, +s: U32) -> GF:
  match fuel:
    case 0n:
      GF{leaf(below(s, 4)), step(s), 0n}
    case 1n++k:
      +a = gen(k, step(s))
      +b = gen(k, gf.s(a))
      +c = gen(k, gf.s(b))
      build(below(s, 8), a, b, c)

type GD is Data:
  GD{+d: S.D, +s: U32}

def gd.d(g: GD) -> S.D:
  match g:
    case GD{d, s}:
      d

def gd.s(g: GD) -> U32:
  match g:
    case GD{d, s}:
      s

def datum(k: U32, +a: GD, +b: GD) -> GD:
  match k:
    case 0:
      GD{S.Atom{}, gd.s(b)}
    case _:
      GD{S.Pair{gd.d(a), gd.d(b)}, gd.s(b)}

def data(fuel: Nat, +s: U32) -> GD:
  match fuel:
    case 0n:
      GD{S.Atom{}, step(s)}
    case 1n++k:
      +a = data(k, step(s))
      +b = data(k, gd.s(a))
      datum(below(s, 3), a, b)

# The seed of case i of a run.
def seed(+run: U32, +i: U32) -> U32:
  step(step((run * 7919 + i * 104729 + 12345 : U32)))

def num(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{n}:
      n

# The first three arguments after the command's name, as numbers (0 for
# one that is missing or not a number).
type Args is Data:
  Args{+a: Nat, +b: Nat, +c: Nat}

def rd(s: String) -> Nat:
  num(Nat.read(s))

def args(xs: List<String>) -> Args:
  match xs:
    case Nil{}:
      Args{0n, 0n, 0n}
    case Con{prog, r1}:
      match r1:
        case Nil{}:
          Args{0n, 0n, 0n}
        case Con{a, r2}:
          match r2:
            case Nil{}:
              Args{rd(a), 0n, 0n}
            case Con{b, r3}:
              match r3:
                case Nil{}:
                  Args{rd(a), rd(b), 0n}
                case Con{c, r4}:
                  Args{rd(a), rd(b), rd(c)}
