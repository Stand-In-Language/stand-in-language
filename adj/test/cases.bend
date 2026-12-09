import Base
import ../../Spec.bend as S
import ../Surface.bend as Sf
import ./Gen.bend as G

# cases RUN COUNT [DEPTH]: COUNT random floor functions, each at one random
# datum, as programs in regular Telomare's syntax that show 1 where the
# program answers what the floor says it means (Surface.bend). A case
# whose answer is over 300 pairs, or whose function (its definitions counted) is over 400 forms, is
# left out and said so. Each case starts at a line `## case I`.

def forms(f: S.Form) -> Nat:
  match f:
    case S.Both{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case S.Then{p, q}:
      1n+Nat.add(forms(p), forms(q))
    case S.If{t, p, q}:
      1n+Nat.add(forms(t), Nat.add(forms(p), forms(q)))
    case S.Twice{p}:
      1n+forms(p)
    case _:
      1n

def forms.all(ds: List<&2, S.Form>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{h, rest}:
      Nat.add(forms(h), forms.all(rest))

def size(f: S.F) -> Nat:
  match f:
    case S.F{ds, body}:
      Nat.add(forms(body), forms.all(ds))

def text(ok: Bool, +i: Nat, +f: S.F, +d: S.D) -> String:
  match ok:
    case True{}:
      "## case " ++ Nat.show(i) ++ "\n" ++ Sf.program(f, d)
    case False{}:
      "## skip " ++ Nat.show(i) ++ "\n"

def one(+i: Nat, +f: S.F, +d: S.D) -> String:
  text(Nat.is_le(S.size(S.mean(f, d)), 300n) && Nat.is_le(size(f), 400n), i, f, d)

def case.at(+run: U32, +i: Nat, +depth: Nat) -> String:
  +g = G.book(depth, G.seed(run, U32.from_nat(i)))
  one(i, G.gb.f(g), G.gd.d(G.data(3n, G.gb.s(g))))

def loop(left: Nat, +i: Nat, +run: U32, +depth: Nat) -> IO(Unit):
  match left:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+k:
      do IO<Unit>:
        IO.write(case.at(run, i, depth))
        loop(k, 1n+i, run, depth)

def depth.of(n: Nat) -> Nat:
  match n:
    case 0n:
      3n
    case 1n+k:
      1n+k

def start(a: G.Args) -> IO(Unit):
  match a:
    case G.Args{run, count, depth}:
      loop(count, 0n, U32.from_nat(run), depth.of(depth))

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    start(G.args(xs))
