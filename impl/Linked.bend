# Linked code answers what the floor means.
#
#   run_mean   L.run(f, d) is S.mean(f, d), for every function of the
#              floor and every datum
#   run_one    so it is what T.one answers on T.of(f): the function with
#              every call written out
#
#   bend impl/Linked.bend --verdict
#
# By induction on the definitions and the form (lk_ok), over a lemma for
# each way linked code is put together (both_ok, seq_ok, twice_ok, if3_ok).
# A part with no call stands on impl/Fast.bend: T.exec on the compiled
# program is T.sem of it (flat_ok).

import Base
import ../Spec.bend as S
import ./Telomare.bend as T
import ./Fast.bend as X
import ./Floor.bend as F
import ./Link.bend as L

# What each piece of linked code does, one step (L.kev looks at its
# definitions first, so each is said for none and for some).
def u_flat(ks: List<&2, L.K>, -co: T.Code, -d: S.D, -c: S.D) -> {T.go(co, d) == L.kev(ks, L.KFlat{co}, d, c) : S.D}:
  match ks:
    case Nil{}:
      {==}
    case Con{g, r}:
      {==}

def u_both(ks: List<&2, L.K>, -p: L.K, -q: L.K, -d: S.D, -c: S.D) -> {S.Pair{L.kev(ks, p, d, S.Atom{}), L.kev(ks, q, d, S.Atom{})} == L.kev(ks, L.KBoth{p, q}, d, c) : S.D}:
  match ks:
    case Nil{}:
      {==}
    case Con{g, r}:
      {==}

def u_then(ks: List<&2, L.K>, -p: L.K, -q: L.K, -d: S.D, -c: S.D) -> {L.kev(ks, q, L.kev(ks, p, d, S.Atom{}), S.Atom{}) == L.kev(ks, L.KThen{p, q}, d, c) : S.D}:
  match ks:
    case Nil{}:
      {==}
    case Con{g, r}:
      {==}

def u_if(ks: List<&2, L.K>, -t: L.K, -b: L.K, -d: S.D, -c: S.D) -> {L.kev(ks, b, d, L.kev(ks, t, d, S.Atom{})) == L.kev(ks, L.KIf{t, b}, d, c) : S.D}:
  match ks:
    case Nil{}:
      {==}
    case Con{g, r}:
      {==}

def u_twice(ks: List<&2, L.K>, -p: L.K, -d: S.D, -c: S.D) -> {L.kev(ks, p, L.kev(ks, p, d, S.Atom{}), S.Atom{}) == L.kev(ks, L.KTwice{p}, d, c) : S.D}:
  match ks:
    case Nil{}:
      {==}
    case Con{g, r}:
      {==}

def u_twg(ks: List<&2, L.K>, -t: L.K, -o: L.K, -d: S.D, -c: S.D) -> {L.kev(ks, o, L.kev(ks, o, d, L.yes()), L.kev(ks, t, L.kev(ks, o, d, L.yes()), S.Atom{})) == L.kev(ks, L.KTwG{t, o}, d, c) : S.D}:
  match ks:
    case Nil{}:
      {==}
    case Con{g, r}:
      {==}

# A branch picks by its condition; an option runs, or leaves the datum.
def br_ok(ks: List<&2, L.K>, -p: L.K, -q: L.K, -d: S.D, c: S.D) -> {S.pick(S.D, c, L.kev(ks, p, d, S.Atom{}), L.kev(ks, q, d, S.Atom{})) == L.kev(ks, L.KBr{p, q}, d, c) : S.D}:
  match ks c:
    case Nil{} S.Atom{}:
      {==}
    case Nil{} S.Pair{x, y}:
      {==}
    case Con{g, r} S.Atom{}:
      {==}
    case Con{g, r} S.Pair{x, y}:
      {==}

def opt_ok(ks: List<&2, L.K>, -p: L.K, -d: S.D, c: S.D) -> {S.pick(S.D, c, L.kev(ks, p, d, S.Atom{}), d) == L.kev(ks, L.KOpt{p}, d, c) : S.D}:
  match ks c:
    case Nil{} S.Atom{}:
      {==}
    case Nil{} S.Pair{x, y}:
      {==}
    case Con{g, r} S.Atom{}:
      {==}
    case Con{g, r} S.Pair{x, y}:
      {==}

# A part with no call, compiled, answers what the program means.
def flat_ok(+ks: List<&2, L.K>, +p: T.Program, +d: S.D) -> {T.sem(p, d, S.Atom{}) == L.kev(ks, L.fin(L.LPure{p}), d, S.Atom{}) : S.D}:
  %u_flat(ks, T.code(T.compile(p)), d, S.Atom{}) : {T.sem(p, d, S.Atom{}) == _ : S.D}
  Equal.sym(S.D, T.one(p, d), T.sem(p, d, S.Atom{}), X.one_sem(p, d))

def both_ok(+ks: List<&2, L.K>, a: L.Lk, b: L.Lk, +d: S.D) -> {L.kev(ks, L.fin(L.both(a, b)), d, S.Atom{}) == S.Pair{L.kev(ks, L.fin(a), d, S.Atom{}), L.kev(ks, L.fin(b), d, S.Atom{})} : S.D}:
  match a b:
    case L.LPure{+x} L.LPure{+y}:
      %flat_ok(ks, x, d) : {L.kev(ks, L.fin(L.LPure{T.Both{x, y}}), d, S.Atom{}) == S.Pair{_, L.kev(ks, L.fin(L.LPure{y}), d, S.Atom{})} : S.D}
      %flat_ok(ks, y, d) : {L.kev(ks, L.fin(L.LPure{T.Both{x, y}}), d, S.Atom{}) == S.Pair{T.sem(x, d, S.Atom{}), _} : S.D}
      Equal.sym(S.D, T.sem(T.Both{x, y}, d, S.Atom{}), L.kev(ks, L.fin(L.LPure{T.Both{x, y}}), d, S.Atom{}), flat_ok(ks, T.Both{x, y}, d))
    case L.LPure{x} L.LGlue{k}:
      Equal.sym(S.D, S.Pair{L.kev(ks, L.fin(L.LPure{x}), d, S.Atom{}), L.kev(ks, k, d, S.Atom{})}, L.kev(ks, L.KBoth{L.fin(L.LPure{x}), k}, d, S.Atom{}), u_both(ks, L.fin(L.LPure{x}), k, d, S.Atom{}))
    case L.LPure{x} L.LWhen{t, o}:
      Equal.sym(S.D, S.Pair{L.kev(ks, L.fin(L.LPure{x}), d, S.Atom{}), L.kev(ks, L.fin(L.LWhen{t, o}), d, S.Atom{})}, L.kev(ks, L.KBoth{L.fin(L.LPure{x}), L.fin(L.LWhen{t, o})}, d, S.Atom{}), u_both(ks, L.fin(L.LPure{x}), L.fin(L.LWhen{t, o}), d, S.Atom{}))
    case L.LGlue{j} L.LPure{y}:
      Equal.sym(S.D, S.Pair{L.kev(ks, j, d, S.Atom{}), L.kev(ks, L.fin(L.LPure{y}), d, S.Atom{})}, L.kev(ks, L.KBoth{j, L.fin(L.LPure{y})}, d, S.Atom{}), u_both(ks, j, L.fin(L.LPure{y}), d, S.Atom{}))
    case L.LGlue{j} L.LGlue{k}:
      Equal.sym(S.D, S.Pair{L.kev(ks, j, d, S.Atom{}), L.kev(ks, k, d, S.Atom{})}, L.kev(ks, L.KBoth{j, k}, d, S.Atom{}), u_both(ks, j, k, d, S.Atom{}))
    case L.LGlue{j} L.LWhen{t, o}:
      Equal.sym(S.D, S.Pair{L.kev(ks, j, d, S.Atom{}), L.kev(ks, L.fin(L.LWhen{t, o}), d, S.Atom{})}, L.kev(ks, L.KBoth{j, L.fin(L.LWhen{t, o})}, d, S.Atom{}), u_both(ks, j, L.fin(L.LWhen{t, o}), d, S.Atom{}))
    case L.LWhen{s, n} L.LPure{y}:
      Equal.sym(S.D, S.Pair{L.kev(ks, L.fin(L.LWhen{s, n}), d, S.Atom{}), L.kev(ks, L.fin(L.LPure{y}), d, S.Atom{})}, L.kev(ks, L.KBoth{L.fin(L.LWhen{s, n}), L.fin(L.LPure{y})}, d, S.Atom{}), u_both(ks, L.fin(L.LWhen{s, n}), L.fin(L.LPure{y}), d, S.Atom{}))
    case L.LWhen{s, n} L.LGlue{k}:
      Equal.sym(S.D, S.Pair{L.kev(ks, L.fin(L.LWhen{s, n}), d, S.Atom{}), L.kev(ks, k, d, S.Atom{})}, L.kev(ks, L.KBoth{L.fin(L.LWhen{s, n}), k}, d, S.Atom{}), u_both(ks, L.fin(L.LWhen{s, n}), k, d, S.Atom{}))
    case L.LWhen{s, n} L.LWhen{t, o}:
      Equal.sym(S.D, S.Pair{L.kev(ks, L.fin(L.LWhen{s, n}), d, S.Atom{}), L.kev(ks, L.fin(L.LWhen{t, o}), d, S.Atom{})}, L.kev(ks, L.KBoth{L.fin(L.LWhen{s, n}), L.fin(L.LWhen{t, o})}, d, S.Atom{}), u_both(ks, L.fin(L.LWhen{s, n}), L.fin(L.LWhen{t, o}), d, S.Atom{}))

def seq_ok(+ks: List<&2, L.K>, a: L.Lk, b: L.Lk, +d: S.D) -> {L.kev(ks, L.fin(L.seq(a, b)), d, S.Atom{}) == L.kev(ks, L.fin(b), L.kev(ks, L.fin(a), d, S.Atom{}), S.Atom{}) : S.D}:
  match a b:
    case L.LPure{+x} L.LPure{+y}:
      %flat_ok(ks, x, d) : {L.kev(ks, L.fin(L.LPure{T.Then{x, y}}), d, S.Atom{}) == L.kev(ks, L.fin(L.LPure{y}), _, S.Atom{}) : S.D}
      %flat_ok(ks, y, T.sem(x, d, S.Atom{})) : {L.kev(ks, L.fin(L.LPure{T.Then{x, y}}), d, S.Atom{}) == _ : S.D}
      Equal.sym(S.D, T.sem(T.Then{x, y}, d, S.Atom{}), L.kev(ks, L.fin(L.LPure{T.Then{x, y}}), d, S.Atom{}), flat_ok(ks, T.Then{x, y}, d))
    case L.LPure{x} L.LGlue{k}:
      %u_then(ks, L.fin(L.LPure{x}), k, d, S.Atom{}) : {_ == L.kev(ks, k, L.kev(ks, L.fin(L.LPure{x}), d, S.Atom{}), S.Atom{}) : S.D}
      {==}
    case L.LPure{x} L.LWhen{t, o}:
      %u_then(ks, L.fin(L.LPure{x}), L.fin(L.LWhen{t, o}), d, S.Atom{}) : {_ == L.kev(ks, L.fin(L.LWhen{t, o}), L.kev(ks, L.fin(L.LPure{x}), d, S.Atom{}), S.Atom{}) : S.D}
      {==}
    case L.LGlue{j} L.LPure{y}:
      %u_then(ks, j, L.fin(L.LPure{y}), d, S.Atom{}) : {_ == L.kev(ks, L.fin(L.LPure{y}), L.kev(ks, j, d, S.Atom{}), S.Atom{}) : S.D}
      {==}
    case L.LGlue{j} L.LGlue{k}:
      %u_then(ks, j, k, d, S.Atom{}) : {_ == L.kev(ks, k, L.kev(ks, j, d, S.Atom{}), S.Atom{}) : S.D}
      {==}
    case L.LGlue{j} L.LWhen{t, o}:
      %u_then(ks, j, L.fin(L.LWhen{t, o}), d, S.Atom{}) : {_ == L.kev(ks, L.fin(L.LWhen{t, o}), L.kev(ks, j, d, S.Atom{}), S.Atom{}) : S.D}
      {==}
    case L.LWhen{s, n} L.LPure{y}:
      %u_then(ks, L.fin(L.LWhen{s, n}), L.fin(L.LPure{y}), d, S.Atom{}) : {_ == L.kev(ks, L.fin(L.LPure{y}), L.kev(ks, L.fin(L.LWhen{s, n}), d, S.Atom{}), S.Atom{}) : S.D}
      {==}
    case L.LWhen{s, n} L.LGlue{k}:
      %u_then(ks, L.fin(L.LWhen{s, n}), k, d, S.Atom{}) : {_ == L.kev(ks, k, L.kev(ks, L.fin(L.LWhen{s, n}), d, S.Atom{}), S.Atom{}) : S.D}
      {==}
    case L.LWhen{s, n} L.LWhen{t, o}:
      %u_then(ks, L.fin(L.LWhen{s, n}), L.fin(L.LWhen{t, o}), d, S.Atom{}) : {_ == L.kev(ks, L.fin(L.LWhen{t, o}), L.kev(ks, L.fin(L.LWhen{s, n}), d, S.Atom{}), S.Atom{}) : S.D}
      {==}

# A doubling of `If{t, x', Same}`, by what its test answered: c is what t
# answers on d.
def tw_when(+ks: List<&2, L.K>, -t: L.K, -x: L.K, -d: S.D, c: S.D, e: {c == L.kev(ks, t, d, S.Atom{}) : S.D}) -> {L.kev(ks, L.KOpt{L.KTwG{t, L.KOpt{x}}}, d, c) == L.kev(ks, L.KOpt{x}, L.kev(ks, L.KOpt{x}, d, c), L.kev(ks, t, L.kev(ks, L.KOpt{x}, d, c), S.Atom{})) : S.D}:
  match c:
    case S.Atom{}:
      %opt_ok(ks, x, d, S.Atom{}) : {L.kev(ks, L.KOpt{L.KTwG{t, L.KOpt{x}}}, d, S.Atom{}) == L.kev(ks, L.KOpt{x}, _, L.kev(ks, t, _, S.Atom{})) : S.D}
      %e : {L.kev(ks, L.KOpt{L.KTwG{t, L.KOpt{x}}}, d, S.Atom{}) == L.kev(ks, L.KOpt{x}, d, _) : S.D}
      %opt_ok(ks, x, d, S.Atom{}) : {L.kev(ks, L.KOpt{L.KTwG{t, L.KOpt{x}}}, d, S.Atom{}) == _ : S.D}
      %opt_ok(ks, L.KTwG{t, L.KOpt{x}}, d, S.Atom{}) : {_ == d : S.D}
      {==}
    case S.Pair{u, v}:
      %opt_ok(ks, x, d, S.Pair{u, v}) : {L.kev(ks, L.KOpt{L.KTwG{t, L.KOpt{x}}}, d, S.Pair{u, v}) == L.kev(ks, L.KOpt{x}, _, L.kev(ks, t, _, S.Atom{})) : S.D}
      %opt_ok(ks, L.KTwG{t, L.KOpt{x}}, d, S.Pair{u, v}) : {_ == L.kev(ks, L.KOpt{x}, L.kev(ks, x, d, S.Atom{}), L.kev(ks, t, L.kev(ks, x, d, S.Atom{}), S.Atom{})) : S.D}
      %u_twg(ks, t, L.KOpt{x}, d, S.Atom{}) : {_ == L.kev(ks, L.KOpt{x}, L.kev(ks, x, d, S.Atom{}), L.kev(ks, t, L.kev(ks, x, d, S.Atom{}), S.Atom{})) : S.D}
      %opt_ok(ks, x, d, L.yes()) : {L.kev(ks, L.KOpt{x}, _, L.kev(ks, t, _, S.Atom{})) == L.kev(ks, L.KOpt{x}, L.kev(ks, x, d, S.Atom{}), L.kev(ks, t, L.kev(ks, x, d, S.Atom{}), S.Atom{})) : S.D}
      {==}

def twice_ok(+ks: List<&2, L.K>, a: L.Lk, +d: S.D) -> {L.kev(ks, L.fin(L.twice(a)), d, S.Atom{}) == L.kev(ks, L.fin(a), L.kev(ks, L.fin(a), d, S.Atom{}), S.Atom{}) : S.D}:
  match a:
    case L.LPure{+x}:
      %flat_ok(ks, x, d) : {L.kev(ks, L.fin(L.LPure{T.Twice{x}}), d, S.Atom{}) == L.kev(ks, L.fin(L.LPure{x}), _, S.Atom{}) : S.D}
      %flat_ok(ks, x, T.sem(x, d, S.Atom{})) : {L.kev(ks, L.fin(L.LPure{T.Twice{x}}), d, S.Atom{}) == _ : S.D}
      Equal.sym(S.D, T.sem(T.Twice{x}, d, S.Atom{}), L.kev(ks, L.fin(L.LPure{T.Twice{x}}), d, S.Atom{}), flat_ok(ks, T.Twice{x}, d))
    case L.LGlue{k}:
      %u_twice(ks, k, d, S.Atom{}) : {_ == L.kev(ks, k, L.kev(ks, k, d, S.Atom{}), S.Atom{}) : S.D}
      {==}
    case L.LWhen{t, x}:
      %u_if(ks, t, L.KOpt{x}, d, S.Atom{}) : {L.kev(ks, L.KIf{t, L.KOpt{L.KTwG{t, L.KOpt{x}}}}, d, S.Atom{}) == L.kev(ks, L.KIf{t, L.KOpt{x}}, _, S.Atom{}) : S.D}
      %u_if(ks, t, L.KOpt{x}, L.kev(ks, L.KOpt{x}, d, L.kev(ks, t, d, S.Atom{})), S.Atom{}) : {L.kev(ks, L.KIf{t, L.KOpt{L.KTwG{t, L.KOpt{x}}}}, d, S.Atom{}) == _ : S.D}
      %u_if(ks, t, L.KOpt{L.KTwG{t, L.KOpt{x}}}, d, S.Atom{}) : {_ == L.kev(ks, L.KOpt{x}, L.kev(ks, L.KOpt{x}, d, L.kev(ks, t, d, S.Atom{})), L.kev(ks, t, L.kev(ks, L.KOpt{x}, d, L.kev(ks, t, d, S.Atom{})), S.Atom{})) : S.D}
      tw_when(ks, t, x, d, L.kev(ks, t, d, S.Atom{}), {==})

# If: a loop's step where its else is Same (then q answers the datum
# itself: h), a choice where it is not.
def choice_ok(+ks: List<&2, L.K>, same: Bool, +t: L.K, -p: L.K, -q: L.K, +d: S.D, h: {Bool.pick(S.D, same, d, L.kev(ks, q, d, S.Atom{})) == L.kev(ks, q, d, S.Atom{}) : S.D}) -> {L.kev(ks, L.fin(L.choice(same, t, p, q)), d, S.Atom{}) == S.pick(S.D, L.kev(ks, t, d, S.Atom{}), L.kev(ks, p, d, S.Atom{}), L.kev(ks, q, d, S.Atom{})) : S.D}:
  match same:
    case True{}:
      %u_if(ks, t, L.KOpt{p}, d, S.Atom{}) : {_ == S.pick(S.D, L.kev(ks, t, d, S.Atom{}), L.kev(ks, p, d, S.Atom{}), L.kev(ks, q, d, S.Atom{})) : S.D}
      %opt_ok(ks, p, d, L.kev(ks, t, d, S.Atom{})) : {_ == S.pick(S.D, L.kev(ks, t, d, S.Atom{}), L.kev(ks, p, d, S.Atom{}), L.kev(ks, q, d, S.Atom{})) : S.D}
      %h : {S.pick(S.D, L.kev(ks, t, d, S.Atom{}), L.kev(ks, p, d, S.Atom{}), d) == S.pick(S.D, L.kev(ks, t, d, S.Atom{}), L.kev(ks, p, d, S.Atom{}), _) : S.D}
      {==}
    case False{}:
      %u_if(ks, t, L.KBr{p, q}, d, S.Atom{}) : {_ == S.pick(S.D, L.kev(ks, t, d, S.Atom{}), L.kev(ks, p, d, S.Atom{}), L.kev(ks, q, d, S.Atom{})) : S.D}
      %br_ok(ks, p, q, d, L.kev(ks, t, d, S.Atom{})) : {_ == S.pick(S.D, L.kev(ks, t, d, S.Atom{}), L.kev(ks, p, d, S.Atom{}), L.kev(ks, q, d, S.Atom{})) : S.D}
      {==}

def if1_ok(+ks: List<&2, L.K>, t: L.Lk, +y: T.Program, +z: T.Program, same: Bool, +d: S.D, h: {Bool.pick(S.D, same, d, L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{})) == L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{}) : S.D}) -> {L.kev(ks, L.fin(L.if1(t, y, z, same)), d, S.Atom{}) == S.pick(S.D, L.kev(ks, L.fin(t), d, S.Atom{}), L.kev(ks, L.fin(L.LPure{y}), d, S.Atom{}), L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{})) : S.D}:
  match t:
    case L.LPure{+x}:
      %flat_ok(ks, T.If{x, T.Br{y, z}}, d) : {_ == S.pick(S.D, L.kev(ks, L.fin(L.LPure{x}), d, S.Atom{}), L.kev(ks, L.fin(L.LPure{y}), d, S.Atom{}), L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{})) : S.D}
      %flat_ok(ks, x, d) : {T.sem(T.If{x, T.Br{y, z}}, d, S.Atom{}) == S.pick(S.D, _, L.kev(ks, L.fin(L.LPure{y}), d, S.Atom{}), L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{})) : S.D}
      %flat_ok(ks, y, d) : {T.sem(T.If{x, T.Br{y, z}}, d, S.Atom{}) == S.pick(S.D, T.sem(x, d, S.Atom{}), _, L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{})) : S.D}
      %flat_ok(ks, z, d) : {T.sem(T.If{x, T.Br{y, z}}, d, S.Atom{}) == S.pick(S.D, T.sem(x, d, S.Atom{}), T.sem(y, d, S.Atom{}), _) : S.D}
      F.br_sem(y, z, d, T.sem(x, d, S.Atom{}))
    case L.LGlue{k}:
      choice_ok(ks, same, k, L.fin(L.LPure{y}), L.fin(L.LPure{z}), d, h)
    case L.LWhen{s, n}:
      choice_ok(ks, same, L.fin(L.LWhen{s, n}), L.fin(L.LPure{y}), L.fin(L.LPure{z}), d, h)

def if2_ok(+ks: List<&2, L.K>, p: L.Lk, t: L.Lk, +z: T.Program, same: Bool, +d: S.D, h: {Bool.pick(S.D, same, d, L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{})) == L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{}) : S.D}) -> {L.kev(ks, L.fin(L.if2(p, t, z, same)), d, S.Atom{}) == S.pick(S.D, L.kev(ks, L.fin(t), d, S.Atom{}), L.kev(ks, L.fin(p), d, S.Atom{}), L.kev(ks, L.fin(L.LPure{z}), d, S.Atom{})) : S.D}:
  match p:
    case L.LPure{y}:
      if1_ok(ks, t, y, z, same, d, h)
    case L.LGlue{k}:
      choice_ok(ks, same, L.fin(t), k, L.fin(L.LPure{z}), d, h)
    case L.LWhen{s, n}:
      choice_ok(ks, same, L.fin(t), L.fin(L.LWhen{s, n}), L.fin(L.LPure{z}), d, h)

def if3_ok(+ks: List<&2, L.K>, q: L.Lk, p: L.Lk, t: L.Lk, same: Bool, +d: S.D, h: {Bool.pick(S.D, same, d, L.kev(ks, L.fin(q), d, S.Atom{})) == L.kev(ks, L.fin(q), d, S.Atom{}) : S.D}) -> {L.kev(ks, L.fin(L.if3(q, p, t, same)), d, S.Atom{}) == S.pick(S.D, L.kev(ks, L.fin(t), d, S.Atom{}), L.kev(ks, L.fin(p), d, S.Atom{}), L.kev(ks, L.fin(q), d, S.Atom{})) : S.D}:
  match q:
    case L.LPure{z}:
      if2_ok(ks, p, t, z, same, d, h)
    case L.LGlue{k}:
      choice_ok(ks, same, L.fin(t), L.fin(p), k, d, h)
    case L.LWhen{s, n}:
      choice_ok(ks, same, L.fin(t), L.fin(p), L.fin(L.LWhen{s, n}), d, h)

# A form that is Same answers the datum itself.
def same_ok(+ks: List<&2, L.K>, q: S.Form, +d: S.D) -> {Bool.pick(S.D, L.is.same(q), d, L.kev(ks, L.fin(L.lk(q)), d, S.Atom{})) == L.kev(ks, L.fin(L.lk(q)), d, S.Atom{}) : S.D}:
  match q:
    case S.Same{}:
      flat_ok(ks, T.Same{}, d)
    case S.Drop{}:
      {==}
    case S.Both{a, b}:
      {==}
    case S.Left{}:
      {==}
    case S.Right{}:
      {==}
    case S.Then{a, b}:
      {==}
    case S.If{t, a, b}:
      {==}
    case S.Twice{a}:
      {==}
    case S.Call{n}:
      {==}

# A form, linked, among its definitions, linked, answers what it means
# among them.
def lk_ok(+ds: List<&2, S.Form>, f: S.Form, +d: S.D) -> {L.kev(L.link.defs(ds), L.fin(L.lk(f)), d, S.Atom{}) == S.form(ds, f, d) : S.D}:
  match ds f:
    case ds S.Same{}:
      Equal.sym(S.D, d, L.kev(L.link.defs(ds), L.fin(L.LPure{T.Same{}}), d, S.Atom{}), flat_ok(L.link.defs(ds), T.Same{}, d))
    case ds S.Drop{}:
      Equal.sym(S.D, S.Atom{}, L.kev(L.link.defs(ds), L.fin(L.LPure{T.Drop{}}), d, S.Atom{}), flat_ok(L.link.defs(ds), T.Drop{}, d))
    case ds S.Both{+p, +q}:
      %lk_ok(ds, p, d) : {L.kev(L.link.defs(ds), L.fin(L.both(L.lk(p), L.lk(q))), d, S.Atom{}) == S.Pair{_, S.form(ds, q, d)} : S.D}
      %lk_ok(ds, q, d) : {L.kev(L.link.defs(ds), L.fin(L.both(L.lk(p), L.lk(q))), d, S.Atom{}) == S.Pair{L.kev(L.link.defs(ds), L.fin(L.lk(p)), d, S.Atom{}), _} : S.D}
      both_ok(L.link.defs(ds), L.lk(p), L.lk(q), d)
    case ds S.Left{}:
      Equal.sym(S.D, S.left(d), L.kev(L.link.defs(ds), L.fin(L.LPure{T.Left{}}), d, S.Atom{}), flat_ok(L.link.defs(ds), T.Left{}, d))
    case ds S.Right{}:
      Equal.sym(S.D, S.right(d), L.kev(L.link.defs(ds), L.fin(L.LPure{T.Right{}}), d, S.Atom{}), flat_ok(L.link.defs(ds), T.Right{}, d))
    case ds S.Then{+p, +q}:
      %lk_ok(ds, p, d) : {L.kev(L.link.defs(ds), L.fin(L.seq(L.lk(p), L.lk(q))), d, S.Atom{}) == S.form(ds, q, _) : S.D}
      %lk_ok(ds, q, L.kev(L.link.defs(ds), L.fin(L.lk(p)), d, S.Atom{})) : {L.kev(L.link.defs(ds), L.fin(L.seq(L.lk(p), L.lk(q))), d, S.Atom{}) == _ : S.D}
      seq_ok(L.link.defs(ds), L.lk(p), L.lk(q), d)
    case ds S.If{+t, +p, +q}:
      %lk_ok(ds, t, d) : {L.kev(L.link.defs(ds), L.fin(L.if3(L.lk(q), L.lk(p), L.lk(t), L.is.same(q))), d, S.Atom{}) == S.pick(S.D, _, S.form(ds, p, d), S.form(ds, q, d)) : S.D}
      %lk_ok(ds, p, d) : {L.kev(L.link.defs(ds), L.fin(L.if3(L.lk(q), L.lk(p), L.lk(t), L.is.same(q))), d, S.Atom{}) == S.pick(S.D, L.kev(L.link.defs(ds), L.fin(L.lk(t)), d, S.Atom{}), _, S.form(ds, q, d)) : S.D}
      %lk_ok(ds, q, d) : {L.kev(L.link.defs(ds), L.fin(L.if3(L.lk(q), L.lk(p), L.lk(t), L.is.same(q))), d, S.Atom{}) == S.pick(S.D, L.kev(L.link.defs(ds), L.fin(L.lk(t)), d, S.Atom{}), L.kev(L.link.defs(ds), L.fin(L.lk(p)), d, S.Atom{}), _) : S.D}
      if3_ok(L.link.defs(ds), L.lk(q), L.lk(p), L.lk(t), L.is.same(q), d, same_ok(L.link.defs(ds), q, d))
    case ds S.Twice{+p}:
      %lk_ok(ds, p, d) : {L.kev(L.link.defs(ds), L.fin(L.twice(L.lk(p))), d, S.Atom{}) == S.form(ds, p, _) : S.D}
      %lk_ok(ds, p, L.kev(L.link.defs(ds), L.fin(L.lk(p)), d, S.Atom{})) : {L.kev(L.link.defs(ds), L.fin(L.twice(L.lk(p))), d, S.Atom{}) == _ : S.D}
      twice_ok(L.link.defs(ds), L.lk(p), d)
    case Nil{} S.Call{n}:
      {==}
    case Con{g, rest} S.Call{0n}:
      lk_ok(rest, g, d)
    case Con{g, rest} S.Call{1n+k}:
      lk_ok(rest, S.Call{k}, d)

def done_k(-r: S.D, k: L.K) -> {r == L.done.k(r, k) : S.D}:
  match k:
    case L.KFlat{co}:
      {==}
    case L.KBoth{p, q}:
      {==}
    case L.KThen{p, q}:
      {==}
    case L.KIf{t, b}:
      {==}
    case L.KBr{p, q}:
      {==}
    case L.KOpt{p}:
      {==}
    case L.KTwice{p}:
      {==}
    case L.KTwG{t, o}:
      {==}
    case L.KCall{n}:
      {==}

def done_ks(-r: S.D, ks: List<&2, L.K>) -> {r == L.done.ks(r, ks) : S.D}:
  match ks:
    case Nil{}:
      {==}
    case Con{g, rest}:
      {==}

# The whole: a function of the floor, linked and run, answers what it
# means.
law run_mean:
  for f: S.F
  for +d: S.D
  {L.run(f, d) == S.mean(f, d) : S.D}

def run_mean(f, d):
  match f:
    case S.F{+defs, +body}:
      %done_ks(L.done.k(L.kev(L.link.defs(defs), L.fin(L.lk(body)), d, S.Atom{}), L.fin(L.lk(body))), L.link.defs(defs)) : {_ == S.form(defs, body, d) : S.D}
      %done_k(L.kev(L.link.defs(defs), L.fin(L.lk(body)), d, S.Atom{}), L.fin(L.lk(body))) : {_ == S.form(defs, body, d) : S.D}
      lk_ok(defs, body, d)

# And so what T.one answers on the function with every call written out
# (the laws `one` and `floor`, by their lemmas).
law run_one:
  for +f: S.F
  for +d: S.D
  {L.run(f, d) == T.one(T.of(f), d) : S.D}

def run_one(f, d):
  %Equal.sym(S.D, T.one(T.of(f), d), T.sem(T.of(f), d, S.Atom{}), X.one_sem(T.of(f), d)) : {L.run(f, d) == _ : S.D}
  %Equal.sym(S.D, T.sem(T.of(f), d, S.Atom{}), S.mean(f, d), F.of_sem(f, d, S.Atom{})) : {L.run(f, d) == _ : S.D}
  run_mean(f, d)
