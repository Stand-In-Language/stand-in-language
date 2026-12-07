import Base
import ../../Spec.bend as S
import ../../closer/tel/Core.bend as Co
import ../Cat.bend as C
import ../Back.bend as B
import ./Gen.bend as G

# back RUN COUNT: is F sound? For COUNT random floor functions f: G(f),
# changed at random places (mut), is given to F. Where F reads a function
# back, G of it must be the term F was given (eq); where the term is not
# one G writes, F must say None. Prints how many were read back and right,
# how many refused, and how many WRONG (read back, and not G of what was
# read): the last is to be 0. Proved is only that F reads back G(f) itself
# (Back.bend's Back.G).

def eq(a: Co.V, b: Co.V) -> Bool:
  match a b:
    case Co.VZero{} Co.VZero{}:
      True{}
    case Co.VEnv{} Co.VEnv{}:
      True{}
    case Co.VGate{} Co.VGate{}:
      True{}
    case Co.VPair{x, y} Co.VPair{u, w}:
      eq(x, u) && eq(y, w)
    case Co.VSetEnv{x} Co.VSetEnv{u}:
      eq(x, u)
    case Co.VLeft{x} Co.VLeft{u}:
      eq(x, u)
    case Co.VRight{x} Co.VRight{u}:
      eq(x, u)
    case Co.VDefer{i, x} Co.VDefer{j, u}:
      U32.is_eq(i, j) && eq(x, u)
    case _ _:
      False{}

def hit(s: U32) -> Bool:
  U32.is_eq(G.below(s, 12), 0)

# x, changed here and there: 0 for Env and back, a pair's halves swapped,
# Left for Right and back, a SetEnv dropped, a Defer's number changed, a
# gate made Env.
def mut(x: Co.V, +s: U32) -> Co.V:
  match x:
    case Co.VZero{}:
      Bool.pick(Co.V, hit(s), Co.VEnv{}, Co.VZero{})
    case Co.VEnv{}:
      Bool.pick(Co.V, hit(s), Co.VZero{}, Co.VEnv{})
    case Co.VGate{}:
      Bool.pick(Co.V, hit(s), Co.VEnv{}, Co.VGate{})
    case Co.VPair{a, b}:
      +ma = mut(a, G.step(s))
      +mb = mut(b, G.step(U32.xor(s, 2654435769)))
      Bool.pick(Co.V, hit(s), Co.VPair{mb, ma}, Co.VPair{ma, mb})
    case Co.VLeft{y}:
      +my = mut(y, G.step(s))
      Bool.pick(Co.V, hit(s), Co.VRight{my}, Co.VLeft{my})
    case Co.VRight{y}:
      +my = mut(y, G.step(s))
      Bool.pick(Co.V, hit(s), Co.VLeft{my}, Co.VRight{my})
    case Co.VSetEnv{y}:
      +my = mut(y, G.step(s))
      Bool.pick(Co.V, hit(s), my, Co.VSetEnv{my})
    case Co.VDefer{+fi, y}:
      +my = mut(y, G.step(s))
      Bool.pick(Co.V, hit(s), Co.VDefer{U32.xor(fi, 1), my}, Co.VDefer{fi, my})
    case Co.VAbort{o, m}:
      Co.VAbort{o, m}

# read back and right, refused, wrong; and how many terms mut left as they
# were
type Tally is Data:
  Tally{+right: Nat, +refused: Nat, +wrong: Nat, +same: Nat}

def count(t: Tally, m: Maybe<&2, S.F>, +same: Bool, +x: Co.V) -> Tally:
  match t:
    case Tally{r, n, w, s}:
      match m:
        case None{}:
          Tally{r, 1n+n, w, Bool.pick(Nat, same, 1n+s, s)}
        case Some{f}:
          Bool.pick(Tally, eq(C.G(f), x), Tally{1n+r, n, w, Bool.pick(Nat, same, 1n+s, s)}, Tally{r, n, 1n+w, s})

def try(+x: Co.V, +y: Co.V, t: Tally) -> Tally:
  count(t, B.Back(y), eq(x, y), y)

def case.at(+run: U32, +i: Nat, t: Tally) -> Tally:
  +g = G.book(3n, G.seed(run, U32.from_nat(i)))
  +x = C.G(G.gb.f(g))
  try(x, mut(x, G.gb.s(g)), t)

def loop(left: Nat, +i: Nat, +run: U32, t: Tally) -> Tally:
  match left:
    case 0n:
      t
    case 1n+k:
      loop(k, 1n+i, run, case.at(run, i, t))

def show(t: Tally) -> String:
  match t:
    case Tally{r, n, w, s}:
      "read back and G of it is the term: " ++ Nat.show(r) ++ " (of them unchanged by mut: " ++ Nat.show(s)
        ++ "); refused: " ++ Nat.show(n) ++ "; WRONG: " ++ Nat.show(w) ++ "\n"

def start(a: G.Args) -> IO(Unit):
  match a:
    case G.Args{run, count, depth}:
      IO.write(show(loop(count, 0n, U32.from_nat(run), Tally{0n, 0n, 0n, 0n})))

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    start(G.args(xs))
