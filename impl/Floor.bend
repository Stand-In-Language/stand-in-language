# The floor is inside the language: T.flat(ds, f) means what f means, and its run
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

# T.flat(ds, f) means what f means.
law flat_sem:
  for +ds: List<&2, S.Form>
  for +f: S.Form
  for +d: S.D
  for +c: S.D
  {T.sem(T.flat(ds, f), d, c) == S.form(ds, f, d) : S.D}

def flat_sem(ds, f, d, c):
  match ds f:
    case ds S.Same{}:
      {==}
    case ds S.Drop{}:
      {==}
    case ds S.Both{p, q}:
      %flat_sem(ds, p, d, S.Atom{}) : {S.Pair{T.sem(T.flat(ds, p), d, S.Atom{}),
        T.sem(T.flat(ds, q), d, S.Atom{})} == S.Pair{_, S.form(ds, q, d)} : S.D}
      %flat_sem(ds, q, d, S.Atom{}) : {S.Pair{T.sem(T.flat(ds, p), d, S.Atom{}),
        T.sem(T.flat(ds, q), d, S.Atom{})}
        == S.Pair{T.sem(T.flat(ds, p), d, S.Atom{}), _} : S.D}
      {==}
    case ds S.Left{}:
      {==}
    case ds S.Right{}:
      {==}
    case ds S.Then{p, q}:
      %flat_sem(ds, p, d, S.Atom{}) :
        {T.sem(T.flat(ds, q), T.sem(T.flat(ds, p), d, S.Atom{}), S.Atom{})
        == S.form(ds, q, _) : S.D}
      flat_sem(ds, q, T.sem(T.flat(ds, p), d, S.Atom{}), S.Atom{})
    case ds S.If{t, p, q}:
      %flat_sem(ds, t, d, S.Atom{}) :
        {T.sem(T.Br{T.flat(ds, p), T.flat(ds, q)}, d, T.sem(T.flat(ds, t), d, S.Atom{}))
        == S.pick(S.D, _, S.form(ds, p, d), S.form(ds, q, d)) : S.D}
      %flat_sem(ds, p, d, S.Atom{}) :
        {T.sem(T.Br{T.flat(ds, p), T.flat(ds, q)}, d, T.sem(T.flat(ds, t), d, S.Atom{}))
        == S.pick(S.D, T.sem(T.flat(ds, t), d, S.Atom{}), _, S.form(ds, q, d)) : S.D}
      %flat_sem(ds, q, d, S.Atom{}) :
        {T.sem(T.Br{T.flat(ds, p), T.flat(ds, q)}, d, T.sem(T.flat(ds, t), d, S.Atom{}))
        == S.pick(S.D, T.sem(T.flat(ds, t), d, S.Atom{}),
          T.sem(T.flat(ds, p), d, S.Atom{}), _) : S.D}
      br_sem(T.flat(ds, p), T.flat(ds, q), d, T.sem(T.flat(ds, t), d, S.Atom{}))
    case ds S.Twice{p}:
      %flat_sem(ds, p, d, S.Atom{}) :
        {T.sem(T.flat(ds, p), T.sem(T.flat(ds, p), d, S.Atom{}), S.Atom{})
        == S.form(ds, p, _) : S.D}
      flat_sem(ds, p, T.sem(T.flat(ds, p), d, S.Atom{}), S.Atom{})

    case Nil{} S.Call{n}:
      {==}
    case Con{g, rest} S.Call{0n}:
      flat_sem(rest, g, d, c)
    case Con{g, rest} S.Call{1n+k}:
      flat_sem(rest, S.Call{k}, d, c)

# The run of T.flat(ds, f) answers what f means.
law flat_out:
  for +ds: List<&2, S.Form>
  for +f: S.Form
  for +d: S.D
  for +c: S.D
  {S.out(T.run.go(T.flat(ds, f), d, c)) == S.form(ds, f, d) : S.D}

def flat_out(ds, f, d, c):
  Equal.trans(S.D, S.out(T.run.go(T.flat(ds, f), d, c)), T.sem(T.flat(ds, f), d, c),
    S.form(ds, f, d), B.out_sem(T.flat(ds, f), d, c), flat_sem(ds, f, d, c))

# The run of T.flat(ds, f) takes the floor's work, to the step.
law flat_time:
  for +ds: List<&2, S.Form>
  for +f: S.Form
  for +d: S.D
  for +c: S.D
  {S.time(T.run.go(T.flat(ds, f), d, c)) == S.toil(ds, f, d) : Nat}

def flat_time(ds, f, d, c):
  match ds f:
    case ds S.Same{}:
      {==}
    case ds S.Drop{}:
      {==}
    case ds S.Both{p, q}:
      %flat_time(ds, p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.time(T.run.go(T.flat(ds, q), d, S.Atom{})))
        == 1n+Nat.add(_, S.toil(ds, q, d)) : Nat}
      %flat_time(ds, q, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.time(T.run.go(T.flat(ds, q), d, S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})), _) : Nat}
      {==}
    case ds S.Left{}:
      {==}
    case ds S.Right{}:
      {==}
    case ds S.Then{p, q}:
      %flat_time(ds, p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.time(T.run.go(T.flat(ds, q), S.out(T.run.go(T.flat(ds, p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(_, S.toil(ds, q, S.form(ds, p, d))) : Nat}
      %flat_out(ds, p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.time(T.run.go(T.flat(ds, q), S.out(T.run.go(T.flat(ds, p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.toil(ds, q, _)) : Nat}
      %flat_time(ds, q, S.out(T.run.go(T.flat(ds, p), d, S.Atom{})), S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.time(T.run.go(T.flat(ds, q), S.out(T.run.go(T.flat(ds, p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})), _) : Nat}
      {==}
    case ds S.If{t, p, q}:
      %flat_time(ds, t, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.flat(ds, p), T.flat(ds, q)}, d,
            S.out(T.run.go(T.flat(ds, t), d, S.Atom{})))))
        == 1n+Nat.add(_,
          S.pick(Nat, S.form(ds, t, d), S.toil(ds, p, d), S.toil(ds, q, d))) : Nat}
      %flat_out(ds, t, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.flat(ds, p), T.flat(ds, q)}, d,
            S.out(T.run.go(T.flat(ds, t), d, S.Atom{})))))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})),
          S.pick(Nat, _, S.toil(ds, p, d), S.toil(ds, q, d))) : Nat}
      %flat_time(ds, p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.flat(ds, p), T.flat(ds, q)}, d,
            S.out(T.run.go(T.flat(ds, t), d, S.Atom{})))))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})),
          S.pick(Nat, S.out(T.run.go(T.flat(ds, t), d, S.Atom{})), _,
            S.toil(ds, q, d))) : Nat}
      %flat_time(ds, q, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.flat(ds, p), T.flat(ds, q)}, d,
            S.out(T.run.go(T.flat(ds, t), d, S.Atom{})))))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})),
          S.pick(Nat, S.out(T.run.go(T.flat(ds, t), d, S.Atom{})),
            S.time(T.run.go(T.flat(ds, p), d, S.Atom{})), _)) : Nat}
      %br_time(T.flat(ds, p), T.flat(ds, q), d, S.out(T.run.go(T.flat(ds, t), d, S.Atom{}))) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})),
          S.time(T.run.go(T.Br{T.flat(ds, p), T.flat(ds, q)}, d,
            S.out(T.run.go(T.flat(ds, t), d, S.Atom{})))))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, t), d, S.Atom{})), _) : Nat}
      {==}
    case ds S.Twice{p}:
      %flat_time(ds, p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.time(T.run.go(T.flat(ds, p), S.out(T.run.go(T.flat(ds, p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(_, S.toil(ds, p, S.form(ds, p, d))) : Nat}
      %flat_out(ds, p, d, S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.time(T.run.go(T.flat(ds, p), S.out(T.run.go(T.flat(ds, p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.toil(ds, p, _)) : Nat}
      %flat_time(ds, p, S.out(T.run.go(T.flat(ds, p), d, S.Atom{})), S.Atom{}) :
        {1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})),
          S.time(T.run.go(T.flat(ds, p), S.out(T.run.go(T.flat(ds, p), d, S.Atom{})),
            S.Atom{})))
        == 1n+Nat.add(S.time(T.run.go(T.flat(ds, p), d, S.Atom{})), _) : Nat}
      {==}
    case Nil{} S.Call{n}:
      {==}
    case Con{g, rest} S.Call{0n}:
      flat_time(rest, g, d, c)
    case Con{g, rest} S.Call{1n+k}:
      flat_time(rest, S.Call{k}, d, c)

# T.of(f): the function's body with its calls written out.
law of_sem:
  for f: S.F
  for +d: S.D
  for +c: S.D
  {T.sem(T.of(f), d, c) == S.mean(f, d) : S.D}

def of_sem(f, d, c):
  match f:
    case S.F{defs, body}:
      flat_sem(defs, body, d, c)

law of_out:
  for f: S.F
  for +d: S.D
  for +c: S.D
  {S.out(T.run.go(T.of(f), d, c)) == S.mean(f, d) : S.D}

def of_out(f, d, c):
  match f:
    case S.F{defs, body}:
      flat_out(defs, body, d, c)

law of_time:
  for f: S.F
  for +d: S.D
  for +c: S.D
  {S.time(T.run.go(T.of(f), d, c)) == S.work(f, d) : Nat}

def of_time(f, d, c):
  match f:
    case S.F{defs, body}:
      flat_time(defs, body, d, c)
