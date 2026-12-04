# The lemmas under the laws, on the counted run (T.run.go) and its bounds.
# Each is by induction on the program; n is the size of the input.

import Base
import ../Spec.bend as S
import ./Telomare.bend as T
import ./Order.bend as O

# Data
# ----

# A half is smaller than the whole by one, at least.
law left_dec:
  for +d: S.D
  O.Le(S.size(S.left(d)), T.dec(S.size(d)))

def left_dec(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      O.add_r(S.size(a), S.size(b))

law right_dec:
  for +d: S.D
  O.Le(S.size(S.right(d)), T.dec(S.size(d)))

def right_dec(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      O.add_l(S.size(a), S.size(b))

law left_le:
  for +d: S.D
  O.Le(S.size(S.left(d)), S.size(d))

def left_le(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      O.trans(S.size(a), Nat.add(S.size(a), S.size(b)),
        1n+Nat.add(S.size(a), S.size(b)),
        O.add_r(S.size(a), S.size(b)),
        O.up(Nat.add(S.size(a), S.size(b))))

law right_le:
  for +d: S.D
  O.Le(S.size(S.right(d)), S.size(d))

def right_le(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      O.trans(S.size(b), Nat.add(S.size(a), S.size(b)),
        1n+Nat.add(S.size(a), S.size(b)),
        O.add_l(S.size(a), S.size(b)),
        O.up(Nat.add(S.size(a), S.size(b))))

law dec_mono:
  for +n: Nat
  for +m: Nat
  for h: O.Le(n, m)
  O.Le(T.dec(n), T.dec(m))

def dec_mono(n, m, h):
  match n m:
    case 0n x:
      O.zero(T.dec(x))
    case 1n+np 0n:
      Empty.absurd(O.Le(np, 0n), O.clash(h))
    case 1n+np 1n+mp:
      h

# The bounds grow with the input
# ------------------------------

law grow_mono:
  for +f: T.Program
  for +n: Nat
  for +m: Nat
  for +h: O.Le(n, m)
  O.Le(T.grow(f, n), T.grow(f, m))

def grow_mono(f, n, m, h):
  match f:
    case T.Same{}:
      h
    case T.Drop{}:
      {==}
    case T.Both{p, q}:
      O.add(T.grow(p, n), T.grow(p, m), T.grow(q, n), T.grow(q, m),
        grow_mono(p, n, m, h), grow_mono(q, n, m, h))
    case T.Left{}:
      dec_mono(n, m, h)
    case T.Right{}:
      dec_mono(n, m, h)
    case T.Then{p, q}:
      grow_mono(q, T.grow(p, n), T.grow(p, m), grow_mono(p, n, m, h))
    case T.If{t, b}:
      grow_mono(b, n, m, h)
    case T.Br{p, q}:
      O.max(T.grow(p, n), T.grow(p, m), T.grow(q, n), T.grow(q, m),
        grow_mono(p, n, m, h), grow_mono(q, n, m, h))
    case T.Twice{p}:
      grow_mono(p, T.grow(p, n), T.grow(p, m), grow_mono(p, n, m, h))

law steps_mono:
  for +f: T.Program
  for +n: Nat
  for +m: Nat
  for +h: O.Le(n, m)
  O.Le(T.steps(f, n), T.steps(f, m))

def steps_mono(f, n, m, h):
  match f:
    case T.Same{}:
      {==}
    case T.Drop{}:
      {==}
    case T.Both{p, q}:
      O.add(T.steps(p, n), T.steps(p, m), T.steps(q, n), T.steps(q, m),
        steps_mono(p, n, m, h), steps_mono(q, n, m, h))
    case T.Left{}:
      {==}
    case T.Right{}:
      {==}
    case T.Then{p, q}:
      O.add(T.steps(p, n), T.steps(p, m),
        T.steps(q, T.grow(p, n)), T.steps(q, T.grow(p, m)),
        steps_mono(p, n, m, h),
        steps_mono(q, T.grow(p, n), T.grow(p, m), grow_mono(p, n, m, h)))
    case T.If{t, b}:
      O.add(T.steps(t, n), T.steps(t, m), T.steps(b, n), T.steps(b, m),
        steps_mono(t, n, m, h), steps_mono(b, n, m, h))
    case T.Br{p, q}:
      O.max(T.steps(p, n), T.steps(p, m), T.steps(q, n), T.steps(q, m),
        steps_mono(p, n, m, h), steps_mono(q, n, m, h))
    case T.Twice{p}:
      O.add(T.steps(p, n), T.steps(p, m),
        T.steps(p, T.grow(p, n)), T.steps(p, T.grow(p, m)),
        steps_mono(p, n, m, h),
        steps_mono(p, T.grow(p, n), T.grow(p, m), grow_mono(p, n, m, h)))

law cells_mono:
  for +f: T.Program
  for +n: Nat
  for +m: Nat
  for +h: O.Le(n, m)
  O.Le(T.cells(f, n), T.cells(f, m))

def cells_mono(f, n, m, h):
  match f:
    case T.Same{}:
      h
    case T.Drop{}:
      h
    case T.Both{p, q}:
      O.add(T.cells(p, n), T.cells(p, m), T.cells(q, n), T.cells(q, m),
        cells_mono(p, n, m, h), cells_mono(q, n, m, h))
    case T.Left{}:
      h
    case T.Right{}:
      h
    case T.Then{p, q}:
      O.max(T.cells(p, n), T.cells(p, m),
        T.cells(q, T.grow(p, n)), T.cells(q, T.grow(p, m)),
        cells_mono(p, n, m, h),
        cells_mono(q, T.grow(p, n), T.grow(p, m), grow_mono(p, n, m, h)))
    case T.If{t, b}:
      O.max(Nat.add(n, T.cells(t, n)), Nat.add(m, T.cells(t, m)),
        T.cells(b, n), T.cells(b, m),
        O.add(n, m, T.cells(t, n), T.cells(t, m), h, cells_mono(t, n, m, h)),
        cells_mono(b, n, m, h))
    case T.Br{p, q}:
      O.max(T.cells(p, n), T.cells(p, m), T.cells(q, n), T.cells(q, m),
        cells_mono(p, n, m, h), cells_mono(q, n, m, h))
    case T.Twice{p}:
      O.max(T.cells(p, n), T.cells(p, m),
        T.cells(p, T.grow(p, n)), T.cells(p, T.grow(p, m)),
        cells_mono(p, n, m, h),
        cells_mono(p, T.grow(p, n), T.grow(p, m), grow_mono(p, n, m, h)))

# The run is inside its bounds
# ----------------------------

# The answer has no more cells than grow says.
law out_grow:
  for +f: T.Program
  for +d: S.D
  for +c: S.D
  O.Le(S.size(S.out(T.run.go(f, d, c))), T.grow(f, S.size(d)))

def out_grow(f, d, c):
  match f:
    case T.Same{}:
      O.refl(S.size(d))
    case T.Drop{}:
      {==}
    case T.Both{p, q}:
      O.add(S.size(S.out(T.run.go(p, d, S.Atom{}))), T.grow(p, S.size(d)),
        S.size(S.out(T.run.go(q, d, S.Atom{}))), T.grow(q, S.size(d)),
        out_grow(p, d, S.Atom{}), out_grow(q, d, S.Atom{}))
    case T.Left{}:
      left_dec(d)
    case T.Right{}:
      right_dec(d)
    case T.Then{p, q}:
      O.trans(
        S.size(S.out(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
        T.grow(q, S.size(S.out(T.run.go(p, d, S.Atom{})))),
        T.grow(q, T.grow(p, S.size(d))),
        out_grow(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
        grow_mono(q, S.size(S.out(T.run.go(p, d, S.Atom{}))),
          T.grow(p, S.size(d)), out_grow(p, d, S.Atom{})))
    case T.If{t, b}:
      out_grow(b, d, S.out(T.run.go(t, d, S.Atom{})))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          O.trans(S.size(S.out(T.run.go(q, d, S.Atom{}))),
            T.grow(q, S.size(d)),
            Nat.max(T.grow(p, S.size(d)), T.grow(q, S.size(d))),
            out_grow(q, d, S.Atom{}),
            O.max_r(T.grow(p, S.size(d)), T.grow(q, S.size(d))))
        case S.Pair{x, y}:
          O.trans(S.size(S.out(T.run.go(p, d, S.Atom{}))),
            T.grow(p, S.size(d)),
            Nat.max(T.grow(p, S.size(d)), T.grow(q, S.size(d))),
            out_grow(p, d, S.Atom{}),
            O.max_l(T.grow(p, S.size(d)), T.grow(q, S.size(d))))
    case T.Twice{p}:
      O.trans(
        S.size(S.out(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
        T.grow(p, S.size(S.out(T.run.go(p, d, S.Atom{})))),
        T.grow(p, T.grow(p, S.size(d))),
        out_grow(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
        grow_mono(p, S.size(S.out(T.run.go(p, d, S.Atom{}))),
          T.grow(p, S.size(d)), out_grow(p, d, S.Atom{})))

# No more steps than steps says.
law time_ok:
  for +f: T.Program
  for +d: S.D
  for +c: S.D
  O.Le(S.time(T.run.go(f, d, c)), T.steps(f, S.size(d)))

def time_ok(f, d, c):
  match f:
    case T.Same{}:
      {==}
    case T.Drop{}:
      {==}
    case T.Both{p, q}:
      O.add(S.time(T.run.go(p, d, S.Atom{})), T.steps(p, S.size(d)),
        S.time(T.run.go(q, d, S.Atom{})), T.steps(q, S.size(d)),
        time_ok(p, d, S.Atom{}), time_ok(q, d, S.Atom{}))
    case T.Left{}:
      {==}
    case T.Right{}:
      {==}
    case T.Then{p, q}:
      O.add(S.time(T.run.go(p, d, S.Atom{})), T.steps(p, S.size(d)),
        S.time(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        T.steps(q, T.grow(p, S.size(d))),
        time_ok(p, d, S.Atom{}),
        O.trans(
          S.time(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
          T.steps(q, S.size(S.out(T.run.go(p, d, S.Atom{})))),
          T.steps(q, T.grow(p, S.size(d))),
          time_ok(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
          steps_mono(q, S.size(S.out(T.run.go(p, d, S.Atom{}))),
            T.grow(p, S.size(d)), out_grow(p, d, S.Atom{}))))
    case T.If{t, b}:
      O.add(S.time(T.run.go(t, d, S.Atom{})), T.steps(t, S.size(d)),
        S.time(T.run.go(b, d, S.out(T.run.go(t, d, S.Atom{})))),
        T.steps(b, S.size(d)),
        time_ok(t, d, S.Atom{}),
        time_ok(b, d, S.out(T.run.go(t, d, S.Atom{}))))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          O.trans(S.time(T.run.go(q, d, S.Atom{})),
            T.steps(q, S.size(d)),
            Nat.max(T.steps(p, S.size(d)), T.steps(q, S.size(d))),
            time_ok(q, d, S.Atom{}),
            O.max_r(T.steps(p, S.size(d)), T.steps(q, S.size(d))))
        case S.Pair{x, y}:
          O.trans(S.time(T.run.go(p, d, S.Atom{})),
            T.steps(p, S.size(d)),
            Nat.max(T.steps(p, S.size(d)), T.steps(q, S.size(d))),
            time_ok(p, d, S.Atom{}),
            O.max_l(T.steps(p, S.size(d)), T.steps(q, S.size(d))))
    case T.Twice{p}:
      O.add(S.time(T.run.go(p, d, S.Atom{})), T.steps(p, S.size(d)),
        S.time(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        T.steps(p, T.grow(p, S.size(d))),
        time_ok(p, d, S.Atom{}),
        O.trans(
          S.time(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
          T.steps(p, S.size(S.out(T.run.go(p, d, S.Atom{})))),
          T.steps(p, T.grow(p, S.size(d))),
          time_ok(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
          steps_mono(p, S.size(S.out(T.run.go(p, d, S.Atom{}))),
            T.grow(p, S.size(d)), out_grow(p, d, S.Atom{}))))

# No more cells than cells says.
law space_ok:
  for +f: T.Program
  for +d: S.D
  for +c: S.D
  O.Le(S.space(T.run.go(f, d, c)), T.cells(f, S.size(d)))

def space_ok(f, d, c):
  match f:
    case T.Same{}:
      O.refl(S.size(d))
    case T.Drop{}:
      O.refl(S.size(d))
    case T.Both{p, q}:
      O.add(S.space(T.run.go(p, d, S.Atom{})), T.cells(p, S.size(d)),
        S.space(T.run.go(q, d, S.Atom{})), T.cells(q, S.size(d)),
        space_ok(p, d, S.Atom{}), space_ok(q, d, S.Atom{}))
    case T.Left{}:
      O.refl(S.size(d))
    case T.Right{}:
      O.refl(S.size(d))
    case T.Then{p, q}:
      O.max(S.space(T.run.go(p, d, S.Atom{})), T.cells(p, S.size(d)),
        S.space(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        T.cells(q, T.grow(p, S.size(d))),
        space_ok(p, d, S.Atom{}),
        O.trans(
          S.space(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
          T.cells(q, S.size(S.out(T.run.go(p, d, S.Atom{})))),
          T.cells(q, T.grow(p, S.size(d))),
          space_ok(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
          cells_mono(q, S.size(S.out(T.run.go(p, d, S.Atom{}))),
            T.grow(p, S.size(d)), out_grow(p, d, S.Atom{}))))
    case T.If{t, b}:
      O.max(Nat.add(S.size(d), S.space(T.run.go(t, d, S.Atom{}))),
        Nat.add(S.size(d), T.cells(t, S.size(d))),
        S.space(T.run.go(b, d, S.out(T.run.go(t, d, S.Atom{})))),
        T.cells(b, S.size(d)),
        O.add_k(S.size(d), S.space(T.run.go(t, d, S.Atom{})),
          T.cells(t, S.size(d)), space_ok(t, d, S.Atom{})),
        space_ok(b, d, S.out(T.run.go(t, d, S.Atom{}))))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          O.trans(S.space(T.run.go(q, d, S.Atom{})),
            T.cells(q, S.size(d)),
            Nat.max(T.cells(p, S.size(d)), T.cells(q, S.size(d))),
            space_ok(q, d, S.Atom{}),
            O.max_r(T.cells(p, S.size(d)), T.cells(q, S.size(d))))
        case S.Pair{x, y}:
          O.trans(S.space(T.run.go(p, d, S.Atom{})),
            T.cells(p, S.size(d)),
            Nat.max(T.cells(p, S.size(d)), T.cells(q, S.size(d))),
            space_ok(p, d, S.Atom{}),
            O.max_l(T.cells(p, S.size(d)), T.cells(q, S.size(d))))
    case T.Twice{p}:
      O.max(S.space(T.run.go(p, d, S.Atom{})), T.cells(p, S.size(d)),
        S.space(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        T.cells(p, T.grow(p, S.size(d))),
        space_ok(p, d, S.Atom{}),
        O.trans(
          S.space(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
          T.cells(p, S.size(S.out(T.run.go(p, d, S.Atom{})))),
          T.cells(p, T.grow(p, S.size(d))),
          space_ok(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
          cells_mono(p, S.size(S.out(T.run.go(p, d, S.Atom{}))),
            T.grow(p, S.size(d)), out_grow(p, d, S.Atom{}))))

# A run holds at least its answer.
law hold:
  for +f: T.Program
  for +d: S.D
  for +c: S.D
  O.Le(S.size(S.out(T.run.go(f, d, c))), S.space(T.run.go(f, d, c)))

def hold(f, d, c):
  match f:
    case T.Same{}:
      O.refl(S.size(d))
    case T.Drop{}:
      O.zero(S.size(d))
    case T.Both{p, q}:
      O.add(S.size(S.out(T.run.go(p, d, S.Atom{}))),
        S.space(T.run.go(p, d, S.Atom{})),
        S.size(S.out(T.run.go(q, d, S.Atom{}))),
        S.space(T.run.go(q, d, S.Atom{})),
        hold(p, d, S.Atom{}), hold(q, d, S.Atom{}))
    case T.Left{}:
      left_le(d)
    case T.Right{}:
      right_le(d)
    case T.Then{p, q}:
      O.trans(
        S.size(S.out(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
        S.space(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        Nat.max(S.space(T.run.go(p, d, S.Atom{})),
          S.space(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
        hold(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
        O.max_r(S.space(T.run.go(p, d, S.Atom{})),
          S.space(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))))
    case T.If{t, b}:
      O.trans(
        S.size(S.out(T.run.go(b, d, S.out(T.run.go(t, d, S.Atom{}))))),
        S.space(T.run.go(b, d, S.out(T.run.go(t, d, S.Atom{})))),
        Nat.max(Nat.add(S.size(d), S.space(T.run.go(t, d, S.Atom{}))),
          S.space(T.run.go(b, d, S.out(T.run.go(t, d, S.Atom{}))))),
        hold(b, d, S.out(T.run.go(t, d, S.Atom{}))),
        O.max_r(Nat.add(S.size(d), S.space(T.run.go(t, d, S.Atom{}))),
          S.space(T.run.go(b, d, S.out(T.run.go(t, d, S.Atom{}))))))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          hold(q, d, S.Atom{})
        case S.Pair{x, y}:
          hold(p, d, S.Atom{})
    case T.Twice{p}:
      O.trans(
        S.size(S.out(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
        S.space(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        Nat.max(S.space(T.run.go(p, d, S.Atom{})),
          S.space(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
        hold(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
        O.max_r(S.space(T.run.go(p, d, S.Atom{})),
          S.space(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))))

# The run answers what the program means
# --------------------------------------

law out_sem:
  for +f: T.Program
  for +d: S.D
  for +c: S.D
  {S.out(T.run.go(f, d, c)) == T.sem(f, d, c) : S.D}

def out_sem(f, d, c):
  match f:
    case T.Same{}:
      {==}
    case T.Drop{}:
      {==}
    case T.Both{p, q}:
      %out_sem(p, d, S.Atom{}) : {S.Pair{S.out(T.run.go(p, d, S.Atom{})),
        S.out(T.run.go(q, d, S.Atom{}))}
        == S.Pair{_, T.sem(q, d, S.Atom{})} : S.D}
      %out_sem(q, d, S.Atom{}) : {S.Pair{S.out(T.run.go(p, d, S.Atom{})),
        S.out(T.run.go(q, d, S.Atom{}))}
        == S.Pair{S.out(T.run.go(p, d, S.Atom{})), _} : S.D}
      {==}
    case T.Left{}:
      {==}
    case T.Right{}:
      {==}
    case T.Then{p, q}:
      %out_sem(p, d, S.Atom{}) :
        {S.out(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))
        == T.sem(q, _, S.Atom{}) : S.D}
      out_sem(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})
    case T.If{t, b}:
      %out_sem(t, d, S.Atom{}) :
        {S.out(T.run.go(b, d, S.out(T.run.go(t, d, S.Atom{}))))
        == T.sem(b, d, _) : S.D}
      out_sem(b, d, S.out(T.run.go(t, d, S.Atom{})))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          out_sem(q, d, S.Atom{})
        case S.Pair{x, y}:
          out_sem(p, d, S.Atom{})
    case T.Twice{p}:
      %out_sem(p, d, S.Atom{}) :
        {S.out(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))
        == T.sem(p, _, S.Atom{}) : S.D}
      out_sem(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})
