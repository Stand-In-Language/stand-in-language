# The command: takes a program file and runs it as a session, lines in,
# shown answers out.
#
#   telomare [one|many|gpu] [text] FILE
#
# The session is LAWS.bend's: the program is called on the atom; an answer
# (show, state) is shown, and while its state is a pair the program is called
# on (the next line, state). The chip is the function the calls go through:
# T.one, T.many or T.gpu.
import Base
import ../../../../Spec.bend as S
import ../../../Telomare.bend as T
import ../../../Lang.bend as L
import ./Gpu.bend as G

# chip: 1 one, 2 many, 3 gpu. text: 1 if lines are text, 0 if data.
type Cfg is Data:
  Cfg{+chip: U32, +text: U32, +path: String}

def arg_kind(s: String) -> U32:
  match s:
    case "one":
      1
    case "many":
      2
    case "gpu":
      3
    case "text":
      4
    case "data":
      5
    case _:
      0

def set(cfg: Cfg, k: U32, s: String) -> Cfg:
  match cfg k:
    case Cfg{c, t, p} 1:
      Cfg{1, t, p}
    case Cfg{c, t, p} 2:
      Cfg{2, t, p}
    case Cfg{c, t, p} 3:
      Cfg{3, t, p}
    case Cfg{c, t, p} 4:
      Cfg{c, 1, p}
    case Cfg{c, t, p} 5:
      Cfg{c, 0, p}
    case Cfg{c, t, p} _:
      Cfg{c, t, s}

def cfg_of(args: List<String>, cfg: Cfg) -> Cfg:
  match args:
    case Nil{}:
      cfg
    case Con{+a, r}:
      cfg_of(r, set(cfg, arg_kind(a), a))

# The world's patience: every step of a session takes one. A loop the
# outside world bounds counts down a number (Bend's rule); this one is
# large enough for four thousand million steps.
def fuel() -> Nat:
  U32.to_nat(4000000000)

def idle(f: File) -> File & Result<&1, &1, U32 & String, String>:
  (f, Done{""})

def fin(io: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  match io:
    case (f, r):
      File.close(f)

# a whole file, read to its end
def slurp(n: Nat, io: File & Result<&1, &1, U32 & String, String>,
  acc: List<&2, String>) -> IO(String):
  match n:
    case 0n:
      do IO<String>:
        fin(io)
        return L.cat_rev(acc, "")
    case 1n+z:
      match io:
        case (f, Fail{e}):
          do IO<String>:
            File.close(f)
            return L.cat_rev(acc, "")
        case (f, Done{SNil{}}):
          do IO<String>:
            File.close(f)
            return L.cat_rev(acc, "")
        case (f, Done{SCon{c, t}}):
          do IO<String>:
            r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 65536)
            slurp(z, r, SCon{c, t} <> acc)

# the text up to the first newline, the text after it, and whether there
# was one
type Cut is Data:
  Cut{+head: String, +rest: String, +found: U32}

def cut_put(c: Char, x: Cut) -> Cut:
  match x:
    case Cut{h, r, f}:
      Cut{SCon{c, h}, r, f}

def cut(s: String) -> Cut:
  match s:
    case SNil{}:
      Cut{"", "", 0}
    case SCon{Chr{10}, t}:
      Cut{"", t, 1}
    case SCon{c, t}:
      cut_put(c, cut(t))

def eval(chip: U32, +co: T.Code, +pl: T.Plan, +d: S.D) -> S.D:
  match chip:
    case 2:
      T.pgo2(co, pl, d)
    case _:
      T.go(co, d)

# gpu: the program runs as T.pexec runs it, and its wide trees of forks
# go to the GPU (impl/Gpu.bend, through OpenCL); on the cores when there
# is no GPU, or the tree is narrow. The answer is T.gpu's.
def answer(+cfg: Cfg, +co: T.Code, +pl: T.Plan, +d: S.D) -> IO(S.D):
  match cfg:
    case Cfg{3, text, path}:
      G.drive(co, pl, d, False{})
    case Cfg{chip, text, path}:
      IO.pure(S.D, eval(chip, co, pl, d))

def out(cfg: Cfg, +d: S.D) -> String:
  match cfg:
    case Cfg{chip, 1, path}:
      L.show_text(d)
    case Cfg{chip, text, path}:
      L.show(d)

def input(cfg: Cfg, +s: String) -> L.Line:
  match cfg:
    case Cfg{chip, 1, path}:
      L.Line{L.d_str(s), True{}}
    case Cfg{chip, text, path}:
      L.read_line(s)

def line_d(x: L.Line) -> S.D:
  match x:
    case L.Line{d, ok}:
      d

def warn(x: L.Line, s: String) -> IO(Unit):
  match x:
    case L.Line{d, True{}}:
      IO.pure(Unit, Unit{})
    case L.Line{d, False{}}:
      IO.print_err("telomare: not a datum, taken as 0: " ++ s)

# where a session is
type Ph is Data:
  PAns{+a: S.D}
  PCut{+st: S.D, +c: Cut}
  PGot{+st: S.D}
  PEnd{+st: S.D, +last: String}

# pend: the pieces of the line being gathered, last first; buf: text read
# and not yet looked at
def loop(n: Nat, ph: Ph, io: File & Result<&1, &1, U32 & String, String>,
  +pend: List<&2, String>, buf: String, +cfg: Cfg, +co: T.Code, +pl: T.Plan) -> IO(Unit):
  match n ph:
    case 0n ph:
      fin(io)
    case 1n+z PAns{S.Atom{}}:
      fin(io)
    case 1n+z PAns{S.Pair{show, S.Atom{}}}:
      do IO<Unit>:
        IO.print(out(cfg, show))
        fin(io)
    case 1n+z PAns{S.Pair{show, st}}:
      do IO<Unit>:
        IO.print(out(cfg, show))
        loop(z, PCut{st, cut(buf)}, io, pend, "", cfg, co, pl)
    case 1n+z PCut{st, Cut{+head, rest, 1}}:
      do IO<Unit>:
        +line : String = L.cat_rev(pend, head)
        +x : L.Line = input(cfg, line)
        warn(x, line)
        a : S.D <- answer(cfg, co, pl, S.Pair{line_d(x), st})
        loop(z, PAns{a}, io, [], rest, cfg, co, pl)
    case 1n+z PCut{st, Cut{head, rest, k}}:
      match io:
        case (f, r):
          do IO<Unit>:
            r2 : File & Result<&1, &1, U32 & String, String> <- File.read(f, 65536)
            loop(z, PGot{st}, r2, head <> pend, "", cfg, co, pl)
    case 1n+z PGot{st}:
      match io:
        case (f, Done{SCon{c, t}}):
          loop(z, PCut{st, cut(SCon{c, t})}, idle(f), pend, "", cfg, co, pl)
        case (f, Done{SNil{}}):
          loop(z, PEnd{st, L.cat_rev(pend, "")}, idle(f), [], "", cfg, co, pl)
        case (f, Fail{e}):
          loop(z, PEnd{st, L.cat_rev(pend, "")}, idle(f), [], "", cfg, co, pl)
    case 1n+z PEnd{st, SNil{}}:
      fin(io)
    case 1n+z PEnd{st, SCon{c, t}}:
      do IO<Unit>:
        +line : String = SCon{c, t}
        +x : L.Line = input(cfg, line)
        warn(x, line)
        a : S.D <- answer(cfg, co, pl, S.Pair{line_d(x), st})
        loop(z, PAns{a}, io, [], "", cfg, co, pl)

# No standard input to read (it cannot be opened): the session has no more
# lines, so the first answer's show is all it shows (LAWS.bend: session on
# no inputs).
def alone(+cfg: Cfg, a: S.D) -> IO(Unit):
  match a:
    case S.Atom{}:
      IO.pure(Unit, Unit{})
    case S.Pair{show, st}:
      IO.print(out(cfg, show))

def opened(r: Result<&1, &1, U32 & String, File>, +cfg: Cfg, +co: T.Code,
  +pl: T.Plan, a: S.D) -> IO(Unit):
  match r:
    case Done{f}:
      loop(fuel(), PAns{a}, idle(f), [], "", cfg, co, pl)
    case Fail{e}:
      alone(cfg, a)

# The program is compiled once (T.compile) and its forks planned once
# (T.plan); each call of the session then runs T.go, T.pgo2 or G.drive.
# T.one(p, d) is T.go(T.code(T.compile(p)), d) by definition, and T.many
# and T.gpu are T.pgo of the same code; G.drive answers as T.pgo (tested,
# not proved: its GPU interpreter is C): the session is LAWS.bend's.
def begin(+cfg: Cfg, p: T.Program) -> IO(Unit):
  +co : T.Code = T.code(T.compile(p))
  +pl : T.Plan = T.plan(co)
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, File> <- File.open("/dev/stdin", "r")
    a : S.D <- answer(cfg, co, pl, S.Atom{})
    opened(r, cfg, co, pl, a)

def report(errs: List<&2, String>) -> IO(Unit):
  match errs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{e, r}:
      do IO<Unit>:
        report(r)
        IO.print_err("telomare: " ++ e)

def compiled(+cfg: Cfg, ps: L.Parsed) -> IO(Unit):
  match ps:
    case L.Parsed{env, Nil{}}:
      begin(cfg, T.of(L.program(env)))
    case L.Parsed{env, Con{e, r}}:
      do IO<Unit>:
        report(Con{e, r})
        IO.exit(1)

def usage() -> IO(Unit):
  do IO<Unit>:
    IO.print_err("usage: telomare [one|many|gpu] [text] FILE")
    IO.print_err("  runs the program in FILE as a session: lines in, shown answers out")
    IO.print_err("  one: one core (default)   many: every core   gpu: the GPU")
    IO.print_err("  text: lines and answers are text, not data")
    IO.exit(2)

def go(cfg: Cfg) -> IO(Unit):
  match cfg:
    case Cfg{chip, text, SNil{}}:
      usage()
    case Cfg{chip, text, SCon{c, t}}:
      do IO<Unit>:
        f : File <- IO.try(File, File.open(SCon{c, t}, "r"))
        r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 65536)
        src : String <- slurp(fuel(), r, [])
        compiled(Cfg{chip, text, ""}, L.parse_text(src))

def start(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      usage()
    case Con{self, rest}:
      go(cfg_of(rest, Cfg{1, 0, ""}))

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    start(args)
