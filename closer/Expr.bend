import Base
import ./tel/Loc.bend as L

# The first-order expression closer writes a program down as, between
# regular Telomare's lambda term (Comp.bend reads it) and the floor
# (Code.bend writes it). A variable is a number; a Let and a Loop bind one.
#
#   EVar{id}                  the variable
#   EZero, EPair, ELeft, ERight, EIf   as the floor's Drop, Both, Left, Right, If
#   ELet{id, x, body}         body, with id for x's answer
#   ELoop{id, init, test, step}
#                             from init: while test (of the state, id) is a
#                             pair, the state becomes step (of id); answers
#                             the state it stops at. At most 2^K rounds
#                             (Code.bend).
#   EAbort{o, v}              the run of this iteration ends here, with v for
#                             what failed and o for where (a refinement
#                             check that fails, an `abort`, a case no
#                             pattern matches). Only ever a Let's value.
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
  ELoop{+id: Nat, +init: E, +test: E, +step: E}
  ECall{+arg: E}
  EAbort{+o: L.Origin, +v: E}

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

# How many calls an expression makes.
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
    case ELoop{id, init, test, step}:
      Nat.add(calls(init), Nat.add(calls(test), calls(step)))
    case ECall{arg}:
      1n+calls(arg)
    case _:
      0n

# May it end the run?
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
    case ELoop{id, init, test, step}:
      ab(init) || ab(test) || ab(step)
    case ECall{arg}:
      ab(arg)
    case EAbort{o, v}:
      True{}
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
    ERight{ELoop{next, EPair{one(), init}, ELeft{EVar{next}},
      ELet{s, ERight{EVar{next}}, EIf{test, tailize(step), EPair{EZero{}, base}}}}},
    1n+next}

# One call, not last. Down: the state is (argument, rounds kept), and each
# round keeps its argument and goes on with the call's. Then the base, of
# the argument the test stopped at. Up: the state is (rounds kept, answer),
# and each round kept gives the step's answer, with the answer so far for
# its call.
def build.top.at(+s: Nat, init: E, test: E, +step: E, base: E, +q: Nat, +d: Nat, +u: Nat) -> Built:
  Built{
    ELet{d,
      ELoop{q, EPair{init, EZero{}},
        ELet{s, ELeft{EVar{q}}, test},
        ELet{s, ELeft{EVar{q}}, upto(step, s, q)}},
      ERight{ELoop{u, EPair{ERight{EVar{d}}, ELet{s, ELeft{EVar{d}}, base}},
        ELeft{EVar{u}},
        EPair{ERight{ELeft{EVar{u}}}, ELet{s, ELeft{ELeft{EVar{u}}}, recall(step, ERight{EVar{u}})}}}}},
    1n+u}

def build.top(+s: Nat, init: E, test: E, +step: E, base: E, +next: Nat) -> Built:
  build.top.at(s, init, test, step, base, next, 1n+next, 1n+1n+next)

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
    case ELoop{id, init, test, step}:
      "(loop x" ++ Nat.show(id) ++ " from " ++ show(init) ++ " while " ++ show(test) ++ " do " ++ show(step) ++ ")"
    case ECall{arg}:
      "CALL " ++ show(arg)
    case EAbort{o, v}:
      "(ABORT" ++ L.origin.suffix(o) ++ " " ++ show(v) ++ ")"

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
    case ELoop{id, init, test, step}:
      1n+Nat.add(size(init), Nat.add(size(test), size(step)))
    case ECall{arg}:
      1n+size(arg)
    case EAbort{o, v}:
      1n+size(v)
    case _:
      1n
