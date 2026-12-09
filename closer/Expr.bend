import Base
import ./tel/Loc.bend as L

# The first-order language closer writes a program down in, between
# regular Telomare's lambda term (Comp.bend reads it) and the floor
# (Code.bend writes it). A variable is a number; a Let binds one.
#
#   EVar{id}                  the variable
#   EZero, EPair, ELeft, ERight, EIf   as the floor's Drop, Both, Left, Right, If
#   ELet{id, x, body}         body, with id for x's answer
#   ETwice{t}                 t, and then t again with the newest variable
#                             bound to what t answered. So a variable s and
#                             `if go(s) then step(s) else s`, doubled K
#                             times over, is a loop of at most 2^K rounds
#                             (loop, below).
#   EApp{fn, arg}             function fn on arg: in a program (Prog), the
#                             fn-th function older than the one this is in
#                             (while a program is read: the fn-th made)
#   EAbort{n, v}              the run of this iteration ends here, with v
#                             for what failed and n (not 0) for where: a
#                             refinement check that fails, an `abort`, a
#                             case no pattern matches
#   ECall{arg}                only while a recursion's step is read: "call
#                             me on arg". build (below) leaves none.
type E is Data:
  EVar{+id: Nat}
  EZero{}
  EPair{+a: E, +b: E}
  ELeft{+x: E}
  ERight{+x: E}
  EIf{+c: E, +t: E, +e: E}
  ELet{+id: Nat, +x: E, +body: E}
  ETwice{+t: E}
  EApp{+fn: Nat, +arg: E}
  EAbort{+n: Nat, +v: E}
  ECall{+arg: E}

# A function: its parameter's variable, and its body. It is called on one
# datum (the arguments, packed).
type Fn is Data:
  Fn{+par: Nat, +body: E}

# A program: its functions, the newest first, each calling only older
# ones; its body, over variable 0, main's input; and where each EAbort's
# number points (number n: the n-th of sites, from 1).
type Prog is Data:
  Prog{+fns: List<&2, Fn>, +main: E, +sites: List<&2, L.Origin>}

# How many times a loop doubles.
def K() -> Nat:
  32n

def twice(n: Nat, e: E) -> E:
  match n:
    case 0n:
      e
    case 1n+k:
      ETwice{twice(k, e)}

# From init: while test (of the state, id) is a pair, the state becomes
# step (of id); answers the state it stops at. At most 2^K rounds.
def loop(+id: Nat, init: E, test: E, step: E) -> E:
  ELet{id, init, twice(K(), EIf{test, step, EVar{id}})}

def is.var(e: E, +id: Nat) -> Bool:
  match e:
    case EVar{j}:
      Nat.is_eq(j, id)
    case _:
      False{}

def let.if(same: Bool, id: Nat, x: E, body: E) -> E:
  match same:
    case True{}:
      x
    case False{}:
      ELet{id, x, body}

# let id = x in body; x itself where body is id.
def mk.let(+id: Nat, x: E, +body: E) -> E:
  let.if(is.var(body, id), id, x, body)

# How many calls of itself an expression makes.
def calls(e: E) -> Nat:
  match e:
    case EPair{a, b}:
      Nat.add(calls(a), calls(b))
    case ELeft{x}:
      calls(x)
    case ERight{x}:
      calls(x)
    case EIf{c, t, f}:
      Nat.add(calls(c), Nat.add(calls(t), calls(f)))
    case ELet{id, x, body}:
      Nat.add(calls(x), calls(body))
    case ETwice{t}:
      calls(t)
    case EApp{fn, arg}:
      calls(arg)
    case EAbort{n, v}:
      calls(v)
    case ECall{arg}:
      1n+calls(arg)
    case _:
      0n

# May it end the run? (A function may.)
def ab(e: E) -> Bool:
  match e:
    case EPair{a, b}:
      ab(a) || ab(b)
    case ELeft{x}:
      ab(x)
    case ERight{x}:
      ab(x)
    case EIf{c, t, f}:
      ab(c) || ab(t) || ab(f)
    case ELet{id, x, body}:
      ab(x) || ab(body)
    case ETwice{t}:
      ab(t)
    case EApp{fn, arg}:
      True{}
    case EAbort{n, v}:
      True{}
    case ECall{arg}:
      ab(arg)
    case _:
      False{}

def none(e: E) -> Bool:
  Nat.is_eq(calls(e), 0n)

def is.call(e: E) -> Bool:
  match e:
    case ECall{arg}:
      True{}
    case _:
      False{}

def call.arg(e: E) -> E:
  match e:
    case ECall{arg}:
      arg
    case other:
      other

# Every call is the last thing done on its way: under Lets and Ifs only,
# and what it answers is what the whole answers.
def tail(e: E) -> Bool:
  match e:
    case ELet{+id, +x, +body}:
      Bool.pick(Bool, is.call(x), none(call.arg(x)) && is.var(body, id), none(x) && tail(body))
    case EIf{c, +t, +f}:
      none(c) && (tail(t) || none(t)) && (tail(f) || none(f))
    case ECall{arg}:
      none(arg)
    case _:
      False{}

# One call, not last, and not under an If: Lets, then the call, then the
# rest.
def top(e: E) -> Bool:
  match e:
    case ELet{id, +x, +body}:
      Bool.pick(Bool, is.call(x), none(call.arg(x)) && none(body), none(x) && top(body))
    case _:
      False{}

def one() -> E:
  EPair{EZero{}, EZero{}}

# A step whose calls are all last, as a step of the loop's state (go on?,
# what): a call goes on with its argument, anything else stops with its
# answer.
def tailize(e: E) -> E:
  match e:
    case ELet{id, +x, body}:
      Bool.pick(E, is.call(x), EPair{one(), call.arg(x)}, ELet{id, x, tailize(body)})
    case EIf{c, t, f}:
      EIf{c, tailize(t), tailize(f)}
    case ECall{arg}:
      EPair{one(), arg}
    case other:
      EPair{EZero{}, other}

# A step as far as its call: (the call's argument, (this round's state, the
# rounds kept so far)).
def upto(e: E, +s: Nat, +q: Nat) -> E:
  match e:
    case ELet{id, +x, body}:
      Bool.pick(E, is.call(x), EPair{call.arg(x), EPair{EVar{s}, ERight{EVar{q}}}}, ELet{id, x, upto(body, s, q)})
    case other:
      EZero{}

# A step with acc where it called itself.
def recall(e: E, +acc: E) -> E:
  match e:
    case ELet{id, +x, body}:
      Bool.pick(E, is.call(x), ELet{id, acc, body}, ELet{id, x, recall(body, acc)})
    case other:
      other

# What a recursion that depends on the input is, as loops.
type Built is Data:
  Built{+e: E, +next: Nat}
  Refused{+why: String}

# No call: if test then step else base.
def build.none(+s: Nat, init: E, test: E, step: E, base: E, next: Nat) -> Built:
  Built{ELet{s, init, EIf{test, step, base}}, next}

# Every call last. The state is (go on?, what): what is the recursion's
# argument while it goes on, and its answer once it stops.
def build.tail(+s: Nat, init: E, test: E, step: E, base: E, +next: Nat) -> Built:
  Built{
    ERight{loop(next, EPair{one(), init}, ELeft{EVar{next}},
      ELet{s, ERight{EVar{next}}, EIf{test, tailize(step), EPair{EZero{}, base}}})},
    1n+next}

# One call, not last. Down: the state is (go on?, (argument, rounds
# kept)), and each round keeps its argument and goes on with the call's.
# Then the base, of the argument the test stopped at. Up: the state is
# (rounds kept, answer), and each round kept gives the step's answer, with
# the answer so far for its call.
def build.top.at(+s: Nat, init: E, test: E, +step: E, base: E, +q: Nat, +w: Nat, +d: Nat, +u: Nat) -> Built:
  Built{
    ELet{d,
      ERight{loop(q, EPair{one(), EPair{init, EZero{}}}, ELeft{EVar{q}},
        ELet{w, ERight{EVar{q}}, ELet{s, ELeft{EVar{w}},
          EIf{test, EPair{one(), upto(step, s, w)}, EPair{EZero{}, EVar{w}}}}})},
      ERight{loop(u, EPair{ERight{EVar{d}}, ELet{s, ELeft{EVar{d}}, base}},
        ELeft{EVar{u}},
        EPair{ERight{ELeft{EVar{u}}}, ELet{s, ELeft{ELeft{EVar{u}}}, recall(step, ERight{EVar{u}})}})}},
    1n+u}

def build.top(+s: Nat, init: E, test: E, +step: E, base: E, +next: Nat) -> Built:
  build.top.at(s, init, test, step, base, next, 1n+next, 1n+1n+next, 1n+1n+1n+next)

def build.pick(clean: Bool, no: Bool, tl: Bool, tp: Bool, +s: Nat, init: E, test: E, step: E, base: E, next: Nat) -> Built:
  match clean no tl tp:
    case False{} _ _ _:
      Refused{"a recursion calls itself inside its own test or base"}
    case True{} True{} _ _:
      build.none(s, init, test, step, base, next)
    case True{} False{} True{} _:
      build.tail(s, init, test, step, base, next)
    case True{} False{} False{} True{}:
      build.top(s, init, test, step, base, next)
    case True{} False{} False{} False{}:
      Refused{"a recursion whose test depends on the input calls itself in a way closer cannot turn into loops: more than once (a tree), or once under an if and not last, or from inside another loop"}

# The recursion {test, step, base} on init, its state the variable s; next
# is the next unused variable.
def build(+s: Nat, init: E, +test: E, +step: E, +base: E, next: Nat) -> Built:
  build.pick(none(test) && none(base), none(step), tail(step), top(step), s, init, test, step, base, next)

# Sets of variables: lists in rising order, each once.
def has(s: List<&2, Nat>, +x: Nat) -> Bool:
  match s:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Nat.is_eq(x, y) || has(rest, x)

def put.at(c: Cmp, +x: Nat, +y: Nat, +rest: List<&2, Nat>, later: List<&2, Nat>) -> List<&2, Nat>:
  match c:
    case LT{}:
      x <> y <> rest
    case EQ{}:
      y <> rest
    case GT{}:
      y <> later

def put(s: List<&2, Nat>, +x: Nat) -> List<&2, Nat>:
  match s:
    case Nil{}:
      [x]
    case Con{+y, +rest}:
      put.at(Nat.cmp(x, y), x, y, rest, put(rest, x))

def union(a: List<&2, Nat>, b: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Nil{}:
      b
    case Con{x, rest}:
      put(union(rest, b), x)

def del.at(same: Bool, y: Nat, rest: List<&2, Nat>, later: List<&2, Nat>) -> List<&2, Nat>:
  match same:
    case True{}:
      rest
    case False{}:
      y <> later

def del(s: List<&2, Nat>, +x: Nat) -> List<&2, Nat>:
  match s:
    case Nil{}:
      []
    case Con{+y, +rest}:
      del.at(Nat.is_eq(x, y), y, rest, del(rest, x))

# An expression, the variables it reads, whether it may end the run, and
# whether it is a doubling (which rebinds the variable just outside it).
type DU is Data:
  DU{+e: E, +u: List<&2, Nat>, +a: Bool, +tw: Bool}

def du.e(d: DU) -> E:
  match d:
    case DU{e, u, a, tw}:
      e

def du.u(d: DU) -> List<&2, Nat>:
  match d:
    case DU{e, u, a, tw}:
      u

def du.a(d: DU) -> Bool:
  match d:
    case DU{e, u, a, tw}:
      a

def du.tw(d: DU) -> Bool:
  match d:
    case DU{e, u, a, tw}:
      tw

def du.one(~k: E -> E, d: DU) -> DU:
  match d:
    case DU{e, u, a, tw}:
      DU{k(e), u, a, False{}}

def du.twice(d: DU) -> DU:
  match d:
    case DU{e, u, a, tw}:
      DU{ETwice{e}, u, a, True{}}

def du.app(+fn: Nat, d: DU) -> DU:
  match d:
    case DU{e, u, a, tw}:
      DU{EApp{fn, e}, u, True{}, False{}}

def du.abort(+n: Nat, d: DU) -> DU:
  match d:
    case DU{e, u, a, tw}:
      DU{EAbort{n, e}, u, True{}, False{}}

def du.pair(a: DU, b: DU) -> DU:
  match a:
    case DU{x, ux, ax, tx}:
      match b:
        case DU{y, uy, ay, ty}:
          DU{EPair{x, y}, union(ux, uy), ax || ay, False{}}

def du.if(c: DU, t: DU, f: DU) -> DU:
  match c:
    case DU{x, ux, ax, tx}:
      match t:
        case DU{y, uy, ay, ty}:
          match f:
            case DU{z, uz, az, tz}:
              DU{EIf{x, y, z}, union(ux, union(uy, uz)), ax || ay || az, False{}}

def du.let.if(keep: Bool, +id: Nat, x: DU, body: DU) -> DU:
  match keep:
    case False{}:
      body
    case True{}:
      match x:
        case DU{ex, ux, ax, tx}:
          match body:
            case DU{eb, ub, ab, tb}:
              DU{ELet{id, ex, eb}, union(ux, del(ub, id)), ax || ab, False{}}

# A Let whose variable its body never reads is its body; unless its value
# may end the run (a check: nothing reads it, and it is why it is there),
# or its body is a doubling (which rebinds this variable).
def du.let(+id: Nat, +x: DU, +body: DU) -> DU:
  du.let.if(has(du.u(body), id) || du.a(x) || du.tw(body), id, x, body)

# The expression without the Lets nothing reads.
def live(e: E) -> DU:
  match e:
    case EVar{+id}:
      DU{EVar{id}, [id], False{}, False{}}
    case EZero{}:
      DU{EZero{}, [], False{}, False{}}
    case EPair{a, b}:
      du.pair(live(a), live(b))
    case ELeft{x}:
      du.one(~(y => ELeft{y}), live(x))
    case ERight{x}:
      du.one(~(y => ERight{y}), live(x))
    case EIf{c, t, f}:
      du.if(live(c), live(t), live(f))
    case ELet{id, x, body}:
      du.let(id, live(x), live(body))
    case ETwice{t}:
      du.twice(live(t))
    case EApp{fn, arg}:
      du.app(fn, live(arg))
    case EAbort{n, v}:
      du.abort(n, live(v))
    case ECall{arg}:
      du.one(~(y => ECall{y}), live(arg))

def pruned(e: E) -> E:
  du.e(live(e))

# A function made while a program is read calls others by the order they
# were made in (0 the first). In a program a call is counted back from
# its own function: base is how many were made before it.
def rel(e: E, +base: Nat) -> E:
  match e:
    case EPair{a, b}:
      EPair{rel(a, base), rel(b, base)}
    case ELeft{x}:
      ELeft{rel(x, base)}
    case ERight{x}:
      ERight{rel(x, base)}
    case EIf{c, t, f}:
      EIf{rel(c, base), rel(t, base), rel(f, base)}
    case ELet{id, x, body}:
      ELet{id, rel(x, base), rel(body, base)}
    case ETwice{t}:
      ETwice{rel(t, base)}
    case EApp{fn, arg}:
      EApp{Nat.sub(Nat.sub(base, 1n), fn), rel(arg, base)}
    case EAbort{n, v}:
      EAbort{n, rel(v, base)}
    case ECall{arg}:
      ECall{rel(arg, base)}
    case other:
      other

# Shown, for reading.
def show(e: E) -> String:
  match e:
    case EVar{id}:
      "x" ++ Nat.show(id)
    case EZero{}:
      "0"
    case EPair{a, b}:
      "(" ++ show(a) ++ ", " ++ show(b) ++ ")"
    case ELeft{x}:
      "left " ++ show(x)
    case ERight{x}:
      "right " ++ show(x)
    case EIf{c, t, f}:
      "(if " ++ show(c) ++ " then " ++ show(t) ++ " else " ++ show(f) ++ ")"
    case ELet{id, x, body}:
      "(let x" ++ Nat.show(id) ++ " = " ++ show(x) ++ " in " ++ show(body) ++ ")"
    case ETwice{t}:
      "twice{" ++ show(t) ++ "}"
    case EApp{fn, arg}:
      "f" ++ Nat.show(fn) ++ "(" ++ show(arg) ++ ")"
    case EAbort{n, v}:
      "(ABORT " ++ Nat.show(n) ++ " " ++ show(v) ++ ")"
    case ECall{arg}:
      "CALL " ++ show(arg)

def size(e: E) -> Nat:
  match e:
    case EPair{a, b}:
      1n+Nat.add(size(a), size(b))
    case ELeft{x}:
      1n+size(x)
    case ERight{x}:
      1n+size(x)
    case EIf{c, t, f}:
      1n+Nat.add(size(c), Nat.add(size(t), size(f)))
    case ELet{id, x, body}:
      1n+Nat.add(size(x), size(body))
    case ETwice{t}:
      1n+size(t)
    case EApp{fn, arg}:
      1n+size(arg)
    case EAbort{n, v}:
      1n+size(v)
    case ECall{arg}:
      1n+size(arg)
    case _:
      1n

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+k:
      k

# What is left of n once e's size is taken from it (a doubling takes all).
def big.go(e: E, n: Nat) -> Nat:
  match e:
    case EPair{a, b}:
      big.go(b, big.go(a, pred(n)))
    case ELeft{x}:
      big.go(x, pred(n))
    case ERight{x}:
      big.go(x, pred(n))
    case EIf{c, t, f}:
      big.go(f, big.go(t, big.go(c, pred(n))))
    case ELet{id, x, body}:
      big.go(body, big.go(x, pred(n)))
    case ETwice{t}:
      0n
    case EApp{fn, arg}:
      big.go(arg, pred(n))
    case EAbort{n2, v}:
      big.go(v, pred(n))
    case ECall{arg}:
      big.go(arg, pred(n))
    case _:
      pred(n)

# Is an expression at least n big?
def big(e: E, n: Nat) -> Bool:
  Nat.is_eq(big.go(e, n), 0n)
