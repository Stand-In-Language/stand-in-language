# closer's command: a program in regular Telomare's syntax (the `.tel` of
# the master and bend branches), run by tel-laws.
#
#   telomare-closer [one|many|gpu] FILE.tel      run it as a session
#   telomare-closer expr FILE.tel                show the expression it is read as
#   telomare-closer floor FILE.tel               show it in tel-laws' own text
#   telomare-closer size FILE.tel                how big each stage is
#
# The file is read by the bend branch's own front end (closer/tel/), turned
# into the floor (Comp.bend, Code.bend), and run by the functions the laws
# name: T.one, T.many, T.gpu's code (impl/Telomare.bend). The session is
# master's, which is LAWS.bend's with text for lines: main is called on 0;
# an answer (text, state) is printed, and while the state is not 0 main is
# called on (the next line, state).
import Base
import ../Spec.bend as S
import ../impl/Telomare.bend as T
import ./tel/Term.bend as Tm
import ./tel/Loc.bend as L
import ./tel/Text.bend as Tx
import ./Term.bend as Ts
import ./Load.bend as Ld
import ./Comp.bend as C
import ./Code.bend as Cd
import ./Expr.bend as X
import ./Data.bend as D

# chip: 1 one, 2 many, 3 gpu; what: 0 run, 1 expr, 2 floor, 3 size
type Cfg is Data:
  Cfg{+chip: U32, +what: U32, +path: String}

def set(cfg: Cfg, +s: String) -> Cfg:
  match cfg:
    case Cfg{c, w, p}:
      match s:
        case "one":
          Cfg{1, w, p}
        case "many":
          Cfg{2, w, p}
        case "gpu":
          Cfg{3, w, p}
        case "expr":
          Cfg{c, 1, p}
        case "floor":
          Cfg{c, 2, p}
        case "size":
          Cfg{c, 3, p}
        case _:
          Cfg{c, w, s}

def cfg.of(args: List<String>, cfg: Cfg) -> Cfg:
  match args:
    case Nil{}:
      cfg
    case Con{a, r}:
      cfg.of(r, set(cfg, a))

# gpu: T.gpu's code is T.many's (T.pgo); the command's OpenCL route is
# impl/bin/telomare's alone (its C reads constructor numbers that are
# named by where impl/Main.bend sits). `floor` prints a program that
# command runs on the GPU.
def eval(chip: U32, +co: T.Code, +pl: T.Plan, +d: S.D) -> IO(S.D):
  match chip:
    case 1:
      IO.pure(S.D, T.go(co, d))
    case _:
      IO.pure(S.D, T.pgo2(co, pl, d))

# What a call answered: an answer, or the end of the run (a check failed).
type Out is Data:
  OAns{+a: S.D}
  OEnd{+text: String}

def settled(a: S.D, +sites: List<&2, L.Origin>) -> Out:
  match a:
    case S.Atom{}:
      OAns{S.Atom{}}
    case S.Pair{at, +x}:
      match at:
        case S.Atom{}:
          OAns{x}
        case S.Pair{n, z}:
          OEnd{"runtime error:\nAborted, " ++ D.abort.text(D.origin(sites, D.count(n)), x)}

# A program with checks answers a result (Code.bend).
def settle(traps: Bool, a: S.D, sites: List<&2, L.Origin>) -> Out:
  match traps:
    case False{}:
      OAns{a}
    case True{}:
      settled(a, sites)

# Where a session is: an answer in hand, or a line.
type Ph is Type:
  PAns{i: Tx.In, o: Out}
  PLine{st: S.D, l: Tx.Line}

def shown(m: Maybe<&2, String>) -> String:
  match m:
    case Some{s}:
      s
    case None{}:
      "error converting display value"

def loop(n: Nat, ph: Ph, +chip: U32, +co: T.Code, +pl: T.Plan, +traps: Bool, +sites: List<&2, L.Origin>) -> IO(Unit):
  match n:
    case 0n:
      IO.die(Unit, 1, "telomare: too many iterations")
    case 1n+z:
      match ph:
        case PAns{i, o}:
          match o:
            case OEnd{text}:
              IO.print(text)
            case OAns{a}:
              match a:
                case S.Atom{}:
                  IO.print("aborted")
                case S.Pair{show, st}:
                  match st:
                    case S.Atom{}:
                      IO.print(shown(D.to.string(show)))
                    case S.Pair{x, y}:
                      do IO<Unit>:
                        IO.print(shown(D.to.string(show)))
                        l : Tx.Line <- Tx.read_line(i)
                        loop(z, PLine{S.Pair{x, y}, l}, chip, co, pl, traps, sites)
        case PLine{st, l}:
          match l:
            case Tx.Line{i, g}:
              match g:
                case Tx.GLine{text}:
                  do IO<Unit>:
                    a : S.D <- eval(chip, co, pl, S.Pair{D.of.string(text), st})
                    loop(z, PAns{i, settle(traps, a, sites)}, chip, co, pl, traps, sites)
                case Tx.GEnd{}:
                  IO.die(Unit, 1, "telomare: <stdin>: hGetLine: end of file")
                case Tx.GErr{msg}:
                  IO.die(Unit, 1, "telomare: <stdin>: hGetLine: " ++ msg)

def session(+chip: U32, p: Cd.Prog) -> IO(Unit):
  match p:
    case Cd.Prog{f, +traps, +sites}:
      +co : T.Code = T.code(T.compile(T.of(f)))
      +pl : T.Plan = T.plan(co)
      do IO<Unit>:
        a : S.D <- eval(chip, co, pl, S.Atom{})
        loop(U32.to_nat(4000000000), PAns{Tx.Closed{}, settle(traps, a, sites)}, chip, co, pl, traps, sites)

def floor.note(p: Cd.Prog) -> String:
  match p:
    case Cd.Prog{f, traps, sites}:
      match traps:
        case False{}:
          D.floor.text(f)
        case True{}:
          "# this program has checks: it answers (0, answer), or (where, what) where one fails\n" ++ D.floor.text(f)

def sizes(+t: Tm.T<Nat>, +e: X.E) -> String:
  +f = Cd.floor(e)
  "term " ++ Nat.show(Ts.size(t)) ++ "\nexpression " ++ Nat.show(X.size(e))
    ++ "\nexpression, live " ++ Nat.show(X.size(Cd.du.e(Cd.live(e))))
    ++ "\nfloor forms " ++ Nat.show(Cd.forms(f)) ++ "\n"

def refuse(why: String) -> IO(Unit):
  do IO<Unit>:
    IO.print_err("telomare-closer: this program is outside what the floor can say here:")
    IO.print_err("  " ++ why)
    IO.exit(1)

def with(r: Result<&2, &2, String, X.E>, what: U32, +chip: U32, +t: Tm.T<Nat>) -> IO(Unit):
  match r:
    case Fail{why}:
      refuse(why)
    case Done{+e}:
      match what:
        case 1:
          IO.print(X.show(Cd.du.e(Cd.live(e))))
        case 2:
          IO.write(floor.note(Cd.prog(e)))
        case 3:
          IO.write(sizes(t, e))
        case _:
          session(chip, Cd.prog(e))

def compiled(r: Result<&2, &2, String, Tm.T<Nat>>, cfg: Cfg) -> IO(Unit):
  match r:
    case Fail{e}:
      do IO<Unit>:
        IO.print_err(e)
        IO.exit(1)
    case Done{+t}:
      match cfg:
        case Cfg{chip, what, path}:
          with(C.expr(t), what, chip, t)

def read(+cfg: Cfg, +file: String, r: Result<&1, &1, String, List<&2, Ld.Src>>) -> IO(Unit):
  match r:
    case Fail{e}:
      do IO<Unit>:
        IO.print_err("telomare-closer: " ++ e)
        IO.exit(1)
    case Done{srcs}:
      compiled(Ld.term(srcs, Ld.module.of(file)), cfg)

def usage() -> IO(Unit):
  do IO<Unit>:
    IO.print_err("usage: telomare-closer [one|many|gpu] [expr|floor|size] FILE.tel")
    IO.print_err("  runs a program in regular Telomare syntax as a session, on tel-laws")
    IO.print_err("  one: one core (default)   many: every core   gpu: the GPU")
    IO.print_err("  expr, floor, size: show what the program is read as, and run nothing")
    IO.exit(2)

def go(+cfg: Cfg) -> IO(Unit):
  match cfg:
    case Cfg{chip, what, SNil{}}:
      usage()
    case Cfg{chip, what, SCon{c, t}}:
      do IO<Unit>:
        r : Result<&1, &1, String, List<&2, Ld.Src>> <- Ld.modules(SCon{c, t})
        read(cfg, SCon{c, t}, r)

def start(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      usage()
    case Con{self, rest}:
      go(cfg.of(rest, Cfg{1, 0, ""}))

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    start(args)
