# Benchmarks: floor programs through T.of, timed on T.one / T.many / T.gpu.
#   bench <chip> <name> <k> <m>     chip: one | many | gpu
import Base
import ../Spec.bend as S
import ./Telomare.bend as T

def tw(n: Nat, f: S.F) -> S.F:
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

def inc() -> S.F:
  S.Both{S.Same{}, S.Drop{}}

# (a, b) -> (a - 1, b + 1) while a is a pair
def addstep() -> S.F:
  S.If{S.Left{},
    S.Both{S.Then{S.Left{}, S.Left{}}, S.Both{S.Right{}, S.Drop{}}},
    S.Same{}}

def full(+k: Nat, +leaf: S.D) -> S.D:
  match k:
    case 0n:
      leaf
    case 1n+p:
      S.Pair{full(p, leaf), full(p, leaf)}

def mapt(+k: Nat, +w: S.F) -> S.F:
  match k:
    case 0n:
      w
    case 1n+p:
      S.Both{S.Then{S.Left{}, mapt(p, w)}, S.Then{S.Right{}, mapt(p, w)}}

def dupt(+k: Nat, +w: S.F) -> S.F:
  match k:
    case 0n:
      w
    case 1n+p:
      S.Both{dupt(p, w), dupt(p, w)}

type Job is Data:
  Job{+f: S.F, +d: S.D}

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
    +p : T.Program = T.of(f)
    +r : S.D = exec(chip, p, d)
    IO.print_err(kind(r))
    +t1 : Nat <- IO.now()
    IO.print(show(r))
    t2 : Nat <- IO.now()
    IO.print_err("ms " ++ Nat.show(Nat.sub(t1, t0)) ++ " show " ++ Nat.show(Nat.sub(t2, t1)))

# the bounds of a job: the size of its input, T.time and T.space at that size
def bound(j: Job) -> IO(Unit):
  Job{f, d} = j
  +p : T.Program = T.of(f)
  +n : Nat = S.size(d)
  IO.print("size " ++ Nat.show(n) ++ " time " ++ Nat.show(T.time(p, n)) ++ " space " ++ Nat.show(T.space(p, n)))

def pick(chip: String, j: Job) -> IO(Unit):
  match chip:
    case "bound":
      bound(j)
    case c:
      timed(c, j)

def go(args: List<String>) -> IO(Unit):
  match args:
    case self <> chip <> name <> k <> m <> rest:
      pick(chip, job(name, nat(k), nat(m)))
    case _:
      IO.print("usage: bench <one|many|gpu|bound> <up|down|add|map|dup|dbl|pong> <k> <m>")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
