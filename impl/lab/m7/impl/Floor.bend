# The floor is inside the language: T.of(f) means what f means, and its run
# takes exactly the floor's work.

import Base
import ../Spec.bend as S
import ./Telomare.bend as T
import ./Order.bend as O
import ./Bounds.bend as B

# A branch picks by its condition.
law br_sem:
  for +p: T.Program
  for +q: T.Program
  for +d: S.D
  for +c: S.D
  {T.sem(T.Br{p, q}, d, c)
    == S.pick(S.D, c, T.sem(p, d, S.Atom{}), T.sem(q, d, S.Atom{})) : S.D}

def br_sem(p, q, d, c):
  match c:
    case S.Atom{}:
      {==}
    case S.Pair{x, y}:
      {==}

law br_time:
  for +p: T.Program
  for +q: T.Program
  for +d: S.D
  for +c: S.D
  {S.time(T.run.go(T.Br{p, q}, d, c))
    == S.pick(Nat, c, S.time(T.run.go(p, d, S.Atom{})),
      S.time(T.run.go(q, d, S.Atom{}))) : Nat}

def br_time(p, q, d, c):
  match c:
    case S.Atom{}:
      {==}
    case S.Pair{x, y}:
      {==}

# T.of(f) means what f means.
law of_sem:
  for +f: S.F
  for +d: S.D
  for +c: S.D
  {T.sem(T.of(f), d, c) == S.mean(f, d) : S.D}

def of_sem(f, d, c):
  match f:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Both{p, q}:
      %of_sem(p, d, S.Atom{}) : {S.Pair{T.sem(T.of(p), d, S.Atom{}),
        T.sem(T.of(q), d, S.Atom{})} == S.Pair{_, S.mean(q, d)} : S.D}
      %of_sem(q, d, S.Atom{}) : {S.Pair{T.sem(T.of(p), d, S.Atom{}),
        T.sem(T.of(q), d, S.Atom{})}
        == S.Pair{T.sem(T.of(p), d, S.Atom{}), _} : S.D}
      {==}
    case S.Left{}:
      {==}
    case S.Right{}:
      {==}
    case S.Then{p, q}:
      %of_sem(p, d, S.Atom{}) :
        {T.sem(T.of(q), T.sem(T.of(p), d, S.Atom{}), S.Atom{})
        == S.mean(q, _) : S.D}
      of_sem(q, T.sem(T.of(p), d, S.Atom{}), S.Atom{})
    case S.If{t, p, q}:
      %of_sem(t, d, S.Atom{}) :
        {T.sem(T.Br{T.of(p), T.of(q)}, d, T.sem(T.of(t), d, S.Atom{}))
        == S.pick(S.D, _, S.mean(p, d), S.mean(q, d)) : S.D}
      %of_sem(p, d, S.Atom{}) :
        {T.sem(T.Br{T.of(p), T.of(q)}, d, T.sem(T.of(t), d, S.Atom{}))
        == S.pick(S.D, T.sem(T.of(t), d, S.Atom{}), _, S.mean(q, d)) : S.D}
      %of_sem(q, d, S.Atom{}) :
        {T.sem(T.Br{T.of(p), T.of(q)}, d, T.sem(T.of(t), d, S.Atom{}))
        == S.pick(S.D, T.sem(T.of(t), d, S.Atom{}),
          T.sem(T.of(p), d, S.Atom{}), _) : S.D}
      br_sem(T.of(p), T.of(q), d, T.sem(T.of(t), d, S.Atom{}))
    case S.Twice{p}:
      %of_sem(p, d, S.Atom{}) :
        {T.sem(T.of(p), T.sem(T.of(p), d, S.Atom{}), S.Atom{})
        == S.mean(p, _) : S.D}
      of_sem(p, T.sem(T.of(p), d, S.Atom{}), S.Atom{})

# The run of T.of(f) answers what f means.
law of_out:
  for +f: S.F
  for +d: S.D
  for +c: S.D
  {S.out(T.run.go(T.of(f), d, c)) == S.mean(f, d) : S.D}

def of_out(f, d, c):
  Equal.trans(S.D, S.out(T.run.go(T.of(f), d, c)), T.sem(T.of(f), d, c),
    S.mean(f, d), B.out_sem(T.of(f), d, c), of_sem(f, d, c))

# The run of T.of(f) takes the floor's work, to the step.
law of_time:
  for +f: S.F
  for +d: S.D
  for +c: S.D
  {S.time(T.run.go(T.of(f), d, c)) == S.work(f, d) : Nat}

def of_time(f, d, c):
  match f:
    case S.Same{}:
      {==}
    case S.Drop{}:
      {==}
    case S.Both{p, q}:
      %of_time(p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.time(T.run.go(T.of(q), d, S.Atom{})))
        == 1n+Nat.add(_, S.work(q, d)) : Nat}
      %of_time(q, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.time(T.run.go(T.of(q), d, S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})), _) : Nat}
      {==}
    case S.Left{}:
      {==}
    case S.Right{}:
      {==}
    case S.Then{p, q}:
      %of_time(p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.time(T.run.go(T.of(q), S.out(T.run.go(T.of(p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(_, S.work(q, S.mean(p, d))) : Nat}
      %of_out(p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.time(T.run.go(T.of(q), S.out(T.run.go(T.of(p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.work(q, _)) : Nat}
      %of_time(q, S.out(T.run.go(T.of(p), d, S.Atom{})), S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.time(T.run.go(T.of(q), S.out(T.run.go(T.of(p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})), _) : Nat}
      {==}
    case S.If{t, p, q}:
      %of_time(t, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.of(p), T.of(q)}, d,
            S.out(T.run.go(T.of(t), d, S.Atom{})))))
        == 1n+Nat.add(_,
          S.pick(Nat, S.mean(t, d), S.work(p, d), S.work(q, d))) : Nat}
      %of_out(t, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.of(p), T.of(q)}, d,
            S.out(T.run.go(T.of(t), d, S.Atom{})))))
        == 1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})),
          S.pick(Nat, _, S.work(p, d), S.work(q, d))) : Nat}
      %of_time(p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.of(p), T.of(q)}, d,
            S.out(T.run.go(T.of(t), d, S.Atom{})))))
        == 1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})),
          S.pick(Nat, S.out(T.run.go(T.of(t), d, S.Atom{})), _,
            S.work(q, d))) : Nat}
      %of_time(q, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.of(p), T.of(q)}, d,
            S.out(T.run.go(T.of(t), d, S.Atom{})))))
        == 1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})),
          S.pick(Nat, S.out(T.run.go(T.of(t), d, S.Atom{})),
            S.time(T.run.go(T.of(p), d, S.Atom{})), _)) : Nat}
      %br_time(T.of(p), T.of(q), d, S.out(T.run.go(T.of(t), d, S.Atom{}))) :
        {1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.of(p), T.of(q)}, d,
            S.out(T.run.go(T.of(t), d, S.Atom{})))))
        == 1n+Nat.add(S.time(T.run.go(T.of(t), d, S.Atom{})), _) : Nat}
      {==}
    case S.Twice{p}:
      %of_time(p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.time(T.run.go(T.of(p), S.out(T.run.go(T.of(p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(_, S.work(p, S.mean(p, d))) : Nat}
      %of_out(p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.time(T.run.go(T.of(p), S.out(T.run.go(T.of(p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.work(p, _)) : Nat}
      %of_time(p, S.out(T.run.go(T.of(p), d, S.Atom{})), S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})),
          S.time(T.run.go(T.of(p), S.out(T.run.go(T.of(p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.of(p), d, S.Atom{})), _) : Nat}
      {==}
