# Benchmarks: floor programs through T.of, timed on T.one / T.many / T.gpu.
#   bench <chip> <name> <k> <m>     chip: one | many | gpu
import Base
import ../Spec.bend as S
import ./Telomare.bend as T
import ./Gpu.bend as G

def tw(n: Nat, f: S.Form) -> S.Form:
  match n:
    case 0n:
      f
    case 1n+p:
      S.Twice{tw(p, f)}

def chain(n: Nat, acc: S.D) -> S.D:
  match n:
    case 0n:
      acc
    case 1n+p:
      chain(p, S.Pair{acc, S.Atom{}})

def lspine(d: S.D, acc: U32) -> U32:
  match d:
    case S.Atom{}:
      acc
    case S.Pair{a, b}:
      lspine(a, (acc + 1 : U32))

def rspine(d: S.D, acc: U32) -> U32:
  match d:
    case S.Atom{}:
      acc
    case S.Pair{a, b}:
      rspine(b, (acc + 1 : U32))

# a bounded digest: mixes the shape down to a depth
def dig(+k: Nat, d: S.D) -> U32:
  match k:
    case 0n:
      7
    case 1n+p:
      match d:
        case S.Atom{}:
          3
        case S.Pair{a, b}:
          +x = dig(p, a)
          +y = dig(p, b)
          ((x * 31 : U32) + (y * 17 : U32) + 1 : U32)

def inc() -> S.Form:
  S.Both{S.Same{}, S.Drop{}}

# (a, b) -> (a - 1, b + 1) while a is a pair
def addstep() -> S.Form:
  S.If{S.Left{},
    S.Both{S.Then{S.Left{}, S.Left{}}, S.Both{S.Right{}, S.Drop{}}},
    S.Same{}}

def full(+k: Nat, +leaf: S.D) -> S.D:
  match k:
    case 0n:
      leaf
    case 1n+p:
      S.Pair{full(p, leaf), full(p, leaf)}

def mapt(+k: Nat, +w: S.Form) -> S.Form:
  match k:
    case 0n:
      w
    case 1n+p:
      S.Both{S.Then{S.Left{}, mapt(p, w)}, S.Then{S.Right{}, mapt(p, w)}}

def dupt(+k: Nat, +w: S.Form) -> S.Form:
  match k:
    case 0n:
      w
    case 1n+p:
      S.Both{dupt(p, w), dupt(p, w)}

# a full tree of depth k whose leaves are each their own (chain(m), atom)
def fullc(+k: Nat, +m: Nat) -> S.D:
  match k:
    case 0n:
      S.Pair{chain(m, S.Atom{}), S.Atom{}}
    case 1n+p:
      S.Pair{fullc(p, m), fullc(p, m)}

type Job is Data:
  Job{+f: S.Form, +d: S.D}

def job(name: String, +k: Nat, +m: Nat) -> Job:
  match name:
    case "up":
      Job{tw(k, inc()), S.Atom{}}
    case "down":
      Job{tw(k, S.If{S.Same{}, S.Left{}, S.Same{}}), chain(m, S.Atom{})}
    case "add":
      Job{tw(k, addstep()), S.Pair{chain(m, S.Atom{}), S.Atom{}}}
    case "map":
      Job{mapt(k, tw(m, addstep())), full(k, S.Pair{chain(1000n, S.Atom{}), S.Atom{}})}
    case "dup":
      Job{dupt(k, tw(m, addstep())), S.Pair{chain(1000n, S.Atom{}), S.Atom{}}}
    case "pong":
      Job{tw(k, S.If{S.Left{}, S.Both{S.Then{S.Left{}, S.Left{}}, S.Both{S.Right{}, S.Drop{}}}, S.Both{S.Right{}, S.Left{}}}), S.Pair{chain(m, S.Atom{}), S.Atom{}}}
    case "tree":
      Job{mapt(k, tw(20n, addstep())), fullc(k, m)}
    case "spin":
      Job{mapt(k, tw(m, S.If{S.Left{}, S.Both{S.Then{S.Left{}, S.Left{}}, S.Both{S.Right{}, S.Drop{}}}, S.Both{S.Right{}, S.Left{}}})), full(k, S.Pair{chain(20n, S.Atom{}), S.Atom{}})}
    case "lazy":
      Job{mapt(k, tw(m, addstep())), full(k, S.Atom{})}
    case "dbl":
      Job{tw(k, S.Both{S.Same{}, S.Same{}}), S.Atom{}}
    case _:
      Job{S.Same{}, S.Atom{}}

def exec(chip: String, +p: T.Program, +d: S.D) -> S.D:
  match chip:
    case "many":
      T.many(p, d)
    case "gpu":
      T.gpu(p, d)
    case _:
      T.one(p, d)

def nat(s: String) -> Nat:
  Maybe.default(&2, Nat, Nat.read(s), 0n)

def show(+r: S.D) -> String:
  U32.show(lspine(r, 0)) ++ " " ++ U32.show(rspine(r, 0)) ++ " " ++ U32.show(dig(12n, r))

def kind(+r: S.D) -> String:
  match r:
    case S.Atom{}:
      "atom"
    case S.Pair{a, b}:
      "pair"

def timed(chip: String, j: Job) -> IO(Unit):
  Job{f, d} = j
  do IO<Unit>:
    t0 : Nat <- IO.now()
    +p : T.Program = T.of(S.F{[], f})
    +r : S.D = exec(chip, p, d)
    IO.print_err(kind(r))
    +t1 : Nat <- IO.now()
    IO.print(show(r))
    t2 : Nat <- IO.now()
    IO.print_err("ms " ++ Nat.show(Nat.sub(t1, t0)) ++ " show " ++ Nat.show(Nat.sub(t2, t1)))

# the bounds of a job: the size of its input, T.time and T.space at that size
def bound(j: Job) -> IO(Unit):
  Job{f, d} = j
  +p : T.Program = T.of(S.F{[], f})
  +n : Nat = S.size(d)
  IO.print("size " ++ Nat.show(n) ++ " time " ++ Nat.show(T.time(p, n)) ++ " space " ++ Nat.show(T.space(p, n)))

# the command's GPU (Gpu.bend): code and plan made first, as the command does
def timed_cl(j: Job) -> IO(Unit):
  Job{f, d} = j
  do IO<Unit>:
    t0 : Nat <- IO.now()
    +co : T.Code = T.code(T.compile(T.of(S.F{[], f})))
    +pl : T.Plan = T.plan(co)
    +r : S.D <- G.drive(co, pl, d, False{})
    IO.print_err(kind(r))
    +t1 : Nat <- IO.now()
    IO.print(show(r))
    t2 : Nat <- IO.now()
    IO.print_err("ms " ++ Nat.show(Nat.sub(t1, t0)) ++ " show " ++ Nat.show(Nat.sub(t2, t1)))

def pick(chip: String, j: Job) -> IO(Unit):
  match chip:
    case "bound":
      bound(j)
    case "cl":
      timed_cl(j)
    case c:
      timed(c, j)

def jobs(r: Nat, +name: String, +k: Nat, +m: Nat) -> List<&2, Job>:
  match r:
    case 0n:
      []
    case 1n+p:
      job(name, k, m) <> jobs(p, name, k, m)

def run_all(+chip: String, js: List<&2, Job>, acc: U32) -> U32:
  match js:
    case Nil{}:
      acc
    case Con{Job{f, d}, r}:
      run_all(chip, r, (acc + lspine(exec(chip, T.of(S.F{[], f}), d), 0) : U32))

# the same job many times over, each on its own data: for jobs too
# short for a clock that counts milliseconds
def many_times(+chip: String, js: List<&2, Job>) -> IO(Unit):
  do IO<Unit>:
    t0 : Nat <- IO.now()
    +s : U32 = run_all(chip, js, 0)
    IO.print_err("sum " ++ U32.show(s))
    t1 : Nat <- IO.now()
    IO.print("total ms " ++ Nat.show(Nat.sub(t1, t0)))

def go(args: List<String>) -> IO(Unit):
  match args:
    case self <> chip <> name <> k <> m <> reps <> rest:
      many_times(chip, jobs(nat(reps), name, nat(k), nat(m)))
    case self <> chip <> name <> k <> m <> rest:
      pick(chip, job(name, nat(k), nat(m)))
    case _:
      IO.print("usage: bench <one|many|gpu|bound> <up|down|add|map|dup|dbl|pong> <k> <m>")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
