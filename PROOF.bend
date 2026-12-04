# The proofs of Telomare's laws (LAWS.bend), one def for each law.
#
#   bend PROOF.bend --verdict
#
# The lemmas they stand on are under impl/:
#   Order.bend    the order on Nat
#   Bounds.bend   the counted run is inside its bounds
#   Floor.bend    the floor is inside the language
#   Fast.bend     the fast evaluator means what the plain one means
#
# A law binds its program and its datum once; a proof reads them many times.
# So each law is first said here over reusable binders (+p, +d), proved, and
# then handed its law's own.

import Base
import ./Spec.bend as S
import ./impl/Telomare.bend as T
import ./LAWS.bend as L
import ./impl/Order.bend as O
import ./impl/Bounds.bend as B
import ./impl/Floor.bend as F
import ./impl/Fast.bend as X

# total: T.run is a function Bend accepts, so it answers.
def L.total(p, d):
  (T.run(p, d), {==})

# time: steps <= steps(p, n) <= n + (steps(p, n) + grow(p, n))
#   <= forms(p) + (n + (steps(p, n) + grow(p, n))).
law time:
  for +p: T.Program
  for +d: S.D
  O.Le(S.time(T.run(p, d)), T.time(p, S.size(d)))

def time(p, d):
  O.trans(S.time(T.run(p, d)),
    T.steps(p, S.size(d)),
    T.time(p, S.size(d)),
    B.time_ok(p, d, S.Atom{}),
    O.trans(T.steps(p, S.size(d)),
      Nat.add(T.steps(p, S.size(d)), T.grow(p, S.size(d))),
      T.time(p, S.size(d)),
      O.add_r(T.steps(p, S.size(d)), T.grow(p, S.size(d))),
      O.trans(Nat.add(T.steps(p, S.size(d)), T.grow(p, S.size(d))),
        Nat.add(S.size(d),
          Nat.add(T.steps(p, S.size(d)), T.grow(p, S.size(d)))),
        T.time(p, S.size(d)),
        O.add_l(S.size(d),
          Nat.add(T.steps(p, S.size(d)), T.grow(p, S.size(d)))),
        O.add_l(T.forms(p),
          Nat.add(S.size(d),
            Nat.add(T.steps(p, S.size(d)), T.grow(p, S.size(d))))))))

def L.time(p, d):
  time(p, d)

# space: cells held <= cells(p, n) <= forms(p) + cells(p, n).
law space:
  for +p: T.Program
  for +d: S.D
  O.Le(S.space(T.run(p, d)), T.space(p, S.size(d)))

def space(p, d):
  O.trans(S.space(T.run(p, d)),
    T.cells(p, S.size(d)),
    T.space(p, S.size(d)),
    B.space_ok(p, d, S.Atom{}),
    O.add_l(T.forms(p), T.cells(p, S.size(d))))

def L.space(p, d):
  space(p, d)

def L.floor(f, d):
  F.of_out(f, d, S.Atom{})

# honest time: the run of T.of(f) takes exactly the floor's work.
law honest_time:
  for +f: S.F
  for +d: S.D
  O.Le(S.work(f, d), S.time(T.run(T.of(f), d)))

def honest_time(f, d):
  %Equal.sym(Nat, S.time(T.run(T.of(f), d)), S.work(f, d),
    F.of_time(f, d, S.Atom{})) : O.Le(S.work(f, d), _)
  O.refl(S.work(f, d))

def L.honest_time(f, d):
  honest_time(f, d)

def L.honest_space(p, d):
  B.hold(p, d, S.Atom{})

law one:
  for +p: T.Program
  for +d: S.D
  {T.one(p, d) == S.out(T.run(p, d)) : S.D}

def one(p, d):
  Equal.trans(S.D, T.one(p, d), T.sem(p, d, S.Atom{}), S.out(T.run(p, d)),
    X.one_sem(p, d),
    Equal.sym(S.D, S.out(T.run(p, d)), T.sem(p, d, S.Atom{}),
      B.out_sem(p, d, S.Atom{})))

def L.one(p, d):
  one(p, d)

law many:
  for +p: T.Program
  for +d: S.D
  {T.many(p, d) == S.out(T.run(p, d)) : S.D}

def many(p, d):
  Equal.trans(S.D, T.many(p, d), T.sem(p, d, S.Atom{}), S.out(T.run(p, d)),
    X.many_sem(p, d),
    Equal.sym(S.D, S.out(T.run(p, d)), T.sem(p, d, S.Atom{}),
      B.out_sem(p, d, S.Atom{})))

def L.many(p, d):
  many(p, d)

law gpu:
  for +p: T.Program
  for +d: S.D
  {T.gpu(p, d) == S.out(T.run(p, d)) : S.D}

def gpu(p, d):
  Equal.trans(S.D, T.gpu(p, d), T.sem(p, d, S.Atom{}), S.out(T.run(p, d)),
    X.gpu_sem(p, d),
    Equal.sym(S.D, S.out(T.run(p, d)), T.sem(p, d, S.Atom{}),
      B.out_sem(p, d, S.Atom{})))

def L.gpu(p, d):
  gpu(p, d)
