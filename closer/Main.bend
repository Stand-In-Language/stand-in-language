# closer's command: a program in regular Telomare's syntax (the `.tel` of
# the master and bend branches), run by tel-laws.
#
#   telomare-closer [one|many|gpu] FILE.tel      run it as a session
#   telomare-closer expr FILE.tel                show the program it is read as
#   telomare-closer floor FILE.tel               show it in tel-laws' own text
#   telomare-closer size FILE.tel                how big each stage is
#
# The file is read by the bend branch's own front end (closer/tel/), read
# to a first-order program (Comp.bend), written as a function of the floor
# (Code.bend), linked (impl/Link.bend: each function once, a call a jump)
# and run. The session is master's, which is LAWS.bend's with text for
# lines: main is called on 0; an answer (text, state) is printed, and while
# the state is not 0 main is called on (the next line, state).
import Base
import ../Spec.bend as S
import ../impl/Telomare.bend as T
import ../impl/Link.bend as Lk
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

# What runs. A program with functions: linked code (one core: where it
# forks is not chosen yet). A program with none is one piece with no call:
# tel-laws' own code and plan, on one core or on every core.
type Run is Data:
  RLinked{+l: Lk.Linked}
  RFlat{+co: T.Code, +pl: T.Plan}

def runner.flat(+co: T.Code) -> Run:
  RFlat{co, T.plan(co)}

def runner(f: S.F) -> Run:
  match f:
    case S.F{defs, body}:
      match defs:
        case Nil{}:
          runner.flat(T.code(T.compile(T.of(S.F{[], body}))))
        case Con{d, rest}:
          RLinked{Lk.link(S.F{Con{d, rest}, body})}

def eval(+r: Run, chip: U32, +d: S.D) -> S.D:
  match r:
    case RLinked{l}:
      Lk.go(l, d)
    case RFlat{+co, +pl}:
      match chip:
        case 1:
          T.go(co, d)
        case _:
          T.pgo2(co, pl, d)

# What a call answered: an answer, or the end of the run (a check failed).
type Out is Data:
  OAns{+a: S.D}
  OEnd{+text: String}

# The program answers a result (Code.bend): (0, answer), or (where, what).
def settle(a: S.D, +sites: List<&2, L.Origin>) -> Out:
  match a:
    case S.Atom{}:
      OAns{S.Atom{}}
    case S.Pair{at, +x}:
      match at:
        case S.Atom{}:
          OAns{x}
        case S.Pair{n, z}:
          OEnd{"runtime error:\nAborted, " ++ D.abort.text(D.origin(sites, D.count(n)), x)}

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

def loop(n: Nat, ph: Ph, +chip: U32, +r: Run, +sites: List<&2, L.Origin>) -> IO(Unit):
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
                        loop(z, PLine{S.Pair{x, y}, l}, chip, r, sites)
        case PLine{st, l}:
          match l:
            case Tx.Line{i, g}:
              match g:
                case Tx.GLine{text}:
                  loop(z, PAns{i, settle(eval(r, chip, S.Pair{D.of.string(text), st}), sites)}, chip, r, sites)
                case Tx.GEnd{}:
                  IO.die(Unit, 1, "telomare: <stdin>: hGetLine: end of file")
                case Tx.GErr{msg}:
                  IO.die(Unit, 1, "telomare: <stdin>: hGetLine: " ++ msg)

def session(+chip: U32, +r: Run, +sites: List<&2, L.Origin>) -> IO(Unit):
  loop(U32.to_nat(4000000000), PAns{Tx.Closed{}, settle(eval(r, chip, S.Atom{}), sites)}, chip, r, sites)

def fns.size(fns: List<&2, X.Fn>) -> Nat:
  match fns:
    case Nil{}:
      0n
    case Con{fn, rest}:
      match fn:
        case X.Fn{par, body}:
          Nat.add(X.size(body), fns.size(rest))

def fns.show(fns: List<&2, X.Fn>, +count: Nat) -> String:
  match fns:
    case Nil{}:
      ""
    case Con{fn, rest}:
      match fn:
        case X.Fn{par, body}:
          fns.show(rest, Nat.sub(count, 1n)) ++ "function " ++ Nat.show(Nat.sub(count, 1n)) ++ " of x" ++ Nat.show(par)
            ++ " (its calls count back from itself: f0 is the one before it):\n  " ++ X.show(body) ++ "\n"

def prog.show(p: X.Prog) -> String:
  match p:
    case X.Prog{+fns, main, sites}:
      fns.show(fns, List.length(&2, X.Fn, fns)) ++ "main of x0:\n  " ++ X.show(main) ++ "\n"

def sizes.of(+t: Tm.T<Nat>, fns: Nat, exprs: Nat, f: S.F) -> String:
  match f:
    case S.F{defs, body}:
      "term " ++ Nat.show(Ts.size(t)) ++ "\nfunctions " ++ Nat.show(fns) ++ "\nexpressions " ++ Nat.show(exprs)
        ++ "\nfloor forms " ++ Nat.show(Nat.add(Cd.forms.all(defs), Cd.forms(body))) ++ "\n"

def sizes(+t: Tm.T<Nat>, +p: X.Prog) -> String:
  match p:
    case X.Prog{+fns, +main, sites}:
      sizes.of(t, List.length(&2, X.Fn, fns), Nat.add(fns.size(fns), X.size(main)), Cd.floor(X.Prog{fns, main, []}))

def refuse(why: String) -> IO(Unit):
  do IO<Unit>:
    IO.print_err("telomare-closer: this program is outside what the floor can say here:")
    IO.print_err("  " ++ why)
    IO.exit(1)

def sites.of(p: X.Prog) -> List<&2, L.Origin>:
  match p:
    case X.Prog{fns, main, sites}:
      sites

def with(r: Result<&2, &2, String, X.Prog>, what: U32, +chip: U32, +t: Tm.T<Nat>) -> IO(Unit):
  match r:
    case Fail{why}:
      refuse(why)
    case Done{+p}:
      match what:
        case 1:
          IO.write(prog.show(p))
        case 2:
          IO.write(D.floor.text(Cd.floor(p)))
        case 3:
          IO.write(sizes(t, p))
        case _:
          session(chip, runner(Cd.floor(p)), sites.of(p))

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
    IO.print_err("  one: one core (default)   many, gpu: every core, where the program has no functions")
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
