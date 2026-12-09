import Base
import ../Load.bend as Ld
import ../Term.bend as Tm
import ../tel/Term.bend as T

# dump FILE.tel: main's lambda term, as the front end lowers it.

def shown(r: Result<&2, &2, String, T.Term2()>) -> String:
  match r:
    case Fail{e}:
      "REFUSED\n" ++ e ++ "\n"
    case Done{+t}:
      "size " ++ Nat.show(Tm.size(t)) ++ "\n" ++ Tm.show(t) ++ "\n"

def out(+file: String, r: Result<&1, &1, String, List<&2, Ld.Src>>) -> String:
  match r:
    case Fail{e}:
      "NOT READ\n" ++ e ++ "\n"
    case Done{srcs}:
      shown(Ld.term(srcs, Ld.module.of(file)))

def go(+file: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, String, List<&2, Ld.Src>> <- Ld.modules(file)
    IO.write(out(file, r))

def arg(xs: List<String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{prog, rest}:
      match rest:
        case Nil{}:
          ""
        case Con{f, more}:
          f

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(arg(args))
