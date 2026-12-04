# What the proofs need of the order on Nat. Le(a, b) is Base's
# Nat.is_le(a, b), said to be True.

import Base

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# False is not True.
def No(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def clash(e: {False{} == True{} : Bool}) -> Empty:
  %e : No(_)
  Unit{}

law zero:
  for +b: Nat
  Le(0n, b)

def zero(b):
  match b:
    case 0n:
      {==}
    case 1n+p:
      {==}

law refl:
  for +a: Nat
  Le(a, a)

def refl(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      refl(p)

law trans:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for ab: Le(a, b)
  for bc: Le(b, c)
  Le(a, c)

def trans(a, b, c, ab, bc):
  match a b c:
    case 0n _ x:
      zero(x)
    case 1n+ap 0n x:
      Empty.absurd(Le(1n+ap, x), clash(ab))
    case 1n+ap 1n+bp 0n:
      Empty.absurd(Le(1n+ap, 0n), clash(bc))
    case 1n+ap 1n+bp 1n+cp:
      trans(ap, bp, cp, ab, bc)

# a <= a + b
law add_r:
  for +a: Nat
  for +b: Nat
  Le(a, Nat.add(a, b))

def add_r(a, b):
  match a:
    case 0n:
      zero(b)
    case 1n+p:
      add_r(p, b)

# a <= 1 + a
law up:
  for +a: Nat
  Le(a, 1n+a)

def up(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      up(p)

# b <= a + b
law add_l:
  for +a: Nat
  for +b: Nat
  Le(b, Nat.add(a, b))

def add_l(a, b):
  match a:
    case 0n:
      refl(b)
    case 1n+p:
      trans(b, Nat.add(p, b), 1n+Nat.add(p, b), add_l(p, b), up(Nat.add(p, b)))

# a <= b  ->  k + a <= k + b
law add_k:
  for +k: Nat
  for +a: Nat
  for +b: Nat
  for ab: Le(a, b)
  Le(Nat.add(k, a), Nat.add(k, b))

def add_k(k, a, b, ab):
  match k:
    case 0n:
      ab
    case 1n+p:
      add_k(p, a, b, ab)

# a <= b  ->  a + k <= b + k
law add_m:
  for +a: Nat
  for +b: Nat
  for +k: Nat
  for ab: Le(a, b)
  Le(Nat.add(a, k), Nat.add(b, k))

def add_m(a, b, k, ab):
  match a b:
    case 0n x:
      add_l(x, k)
    case 1n+ap 0n:
      Empty.absurd(Le(Nat.add(1n+ap, k), Nat.add(0n, k)), clash(ab))
    case 1n+ap 1n+bp:
      add_m(ap, bp, k, ab)

# a <= b, c <= d  ->  a + c <= b + d
law add:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for ab: Le(a, b)
  for cd: Le(c, d)
  Le(Nat.add(a, c), Nat.add(b, d))

def add(a, b, c, d, ab, cd):
  trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d),
    add_m(a, b, c, ab), add_k(b, c, d, cd))

# a <= max(a, b)
law max_l:
  for +a: Nat
  for +b: Nat
  Le(a, Nat.max(a, b))

def max_l(a, b):
  match a b:
    case 0n x:
      zero(Nat.max(0n, x))
    case 1n+ap 0n:
      refl(ap)
    case 1n+ap 1n+bp:
      max_l(ap, bp)

# b <= max(a, b)
law max_r:
  for +a: Nat
  for +b: Nat
  Le(b, Nat.max(a, b))

def max_r(a, b):
  match a b:
    case 0n x:
      refl(x)
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      max_r(ap, bp)

# a <= c, b <= c  ->  max(a, b) <= c
law max_in:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for ac: Le(a, c)
  for bc: Le(b, c)
  Le(Nat.max(a, b), c)

def max_in(a, b, c, ac, bc):
  match a b c:
    case 0n x y:
      bc
    case 1n+ap 0n y:
      ac
    case 1n+ap 1n+bp 0n:
      Empty.absurd(Le(Nat.max(1n+ap, 1n+bp), 0n), clash(ac))
    case 1n+ap 1n+bp 1n+cp:
      max_in(ap, bp, cp, ac, bc)

# a <= b, c <= d  ->  max(a, c) <= max(b, d)
law max:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for ab: Le(a, b)
  for cd: Le(c, d)
  Le(Nat.max(a, c), Nat.max(b, d))

def max(a, b, c, d, ab, cd):
  max_in(a, c, Nat.max(b, d),
    trans(a, b, Nat.max(b, d), ab, max_l(b, d)),
    trans(c, d, Nat.max(b, d), cd, max_r(b, d)))
