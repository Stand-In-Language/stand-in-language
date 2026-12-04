import Base
import ../../../Spec.bend as S
import ../../Telomare.bend as T

# cells of d, and the size of a code, counted in C without taking them
def Gx.count(d: S.D, c: T.Code) -> IO(U32 & U32):
  import "./gx.c"

def shw(r: U32 & U32) -> IO(Unit):
  match r:
    case (n, m):
      IO.print(U32.show(n) ++ " " ++ U32.show(m))

def main() -> IO(Unit):
  +d = {S.Pair{S.Pair{S.Atom{}, S.Atom{}}, S.Atom{}} : S.D}
  +c = T.code(T.compile(T.of(S.Both{S.Then{S.Left{}, S.Left{}}, S.Right{}})))
  do IO<Unit>:
    r : U32 & U32 <- Gx.count(d, c)
    shw(r)
