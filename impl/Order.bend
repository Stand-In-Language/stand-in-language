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

# Sums, rearranged
# ----------------

# a + 0 <= a
law add_z:
  for +a: Nat
  Le(Nat.add(a, 0n), a)

def add_z(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      add_z(p)

# a <= a + 0
law add_z2:
  for +a: Nat
  Le(a, Nat.add(a, 0n))

def add_z2(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      add_z2(p)

# (a + b) + c <= a + (b + c)
law assoc_l:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  Le(Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)))

def assoc_l(a, b, c):
  match a:
    case 0n:
      refl(Nat.add(b, c))
    case 1n+p:
      assoc_l(p, b, c)

# a + (b + c) <= (a + b) + c
law assoc_r:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  Le(Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c))

def assoc_r(a, b, c):
  match a:
    case 0n:
      refl(Nat.add(b, c))
    case 1n+p:
      assoc_r(p, b, c)

# 1 + (a + b) <= a + (1 + b)
law succ_r:
  for +a: Nat
  for +b: Nat
  Le(1n+Nat.add(a, b), Nat.add(a, 1n+b))

def succ_r(a, b):
  match a:
    case 0n:
      refl(1n+b)
    case 1n+p:
      succ_r(p, b)

# a + b <= b + a
law comm:
  for +a: Nat
  for +b: Nat
  Le(Nat.add(a, b), Nat.add(b, a))

def comm(a, b):
  match a:
    case 0n:
      add_z2(b)
    case 1n+p:
      trans(1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        comm(p, b), succ_r(b, p))

# (a + b) + (c + d) <= (a + c) + (b + d)
law swap4:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  Le(Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(Nat.add(a, c), Nat.add(b, d)))

def swap4(a, b, c, d):
  trans(Nat.add(Nat.add(a, b), Nat.add(c, d)),
    Nat.add(a, Nat.add(b, Nat.add(c, d))),
    Nat.add(Nat.add(a, c), Nat.add(b, d)),
    assoc_l(a, b, Nat.add(c, d)),
    trans(Nat.add(a, Nat.add(b, Nat.add(c, d))),
      Nat.add(a, Nat.add(Nat.add(b, c), d)),
      Nat.add(Nat.add(a, c), Nat.add(b, d)),
      add_k(a, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d),
        assoc_r(b, c, d)),
      trans(Nat.add(a, Nat.add(Nat.add(b, c), d)),
        Nat.add(a, Nat.add(Nat.add(c, b), d)),
        Nat.add(Nat.add(a, c), Nat.add(b, d)),
        add_k(a, Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d),
          add_m(Nat.add(b, c), Nat.add(c, b), d, comm(b, c))),
        trans(Nat.add(a, Nat.add(Nat.add(c, b), d)),
          Nat.add(a, Nat.add(c, Nat.add(b, d))),
          Nat.add(Nat.add(a, c), Nat.add(b, d)),
          add_k(a, Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)),
            assoc_l(c, b, d)),
          assoc_r(a, c, Nat.add(b, d))))))

# Products
# --------

# a*w + b*w <= (a + b)*w
law dist_le:
  for +a: Nat
  for +b: Nat
  for +w: Nat
  Le(Nat.add(Nat.mul(a, w), Nat.mul(b, w)), Nat.mul(Nat.add(a, b), w))

def dist_le(a, b, w):
  match a:
    case 0n:
      refl(Nat.mul(b, w))
    case 1n+p:
      trans(Nat.add(Nat.add(w, Nat.mul(p, w)), Nat.mul(b, w)),
        Nat.add(w, Nat.add(Nat.mul(p, w), Nat.mul(b, w))),
        Nat.add(w, Nat.mul(Nat.add(p, b), w)),
        assoc_l(w, Nat.mul(p, w), Nat.mul(b, w)),
        add_k(w, Nat.add(Nat.mul(p, w), Nat.mul(b, w)),
          Nat.mul(Nat.add(p, b), w), dist_le(p, b, w)))

# (a + b)*w <= a*w + b*w
law dist_ge:
  for +a: Nat
  for +b: Nat
  for +w: Nat
  Le(Nat.mul(Nat.add(a, b), w), Nat.add(Nat.mul(a, w), Nat.mul(b, w)))

def dist_ge(a, b, w):
  match a:
    case 0n:
      refl(Nat.mul(b, w))
    case 1n+p:
      trans(Nat.add(w, Nat.mul(Nat.add(p, b), w)),
        Nat.add(w, Nat.add(Nat.mul(p, w), Nat.mul(b, w))),
        Nat.add(Nat.add(w, Nat.mul(p, w)), Nat.mul(b, w)),
        add_k(w, Nat.mul(Nat.add(p, b), w),
          Nat.add(Nat.mul(p, w), Nat.mul(b, w)), dist_ge(p, b, w)),
        assoc_r(w, Nat.mul(p, w), Nat.mul(b, w)))

# a <= b  ->  a*w <= b*w
law mul_l:
  for +a: Nat
  for +b: Nat
  for +w: Nat
  for ab: Le(a, b)
  Le(Nat.mul(a, w), Nat.mul(b, w))

def mul_l(a, b, w, ab):
  match a b:
    case 0n x:
      zero(Nat.mul(x, w))
    case 1n+ap 0n:
      Empty.absurd(Le(Nat.mul(1n+ap, w), 0n), clash(ab))
    case 1n+ap 1n+bp:
      add_k(w, Nat.mul(ap, w), Nat.mul(bp, w), mul_l(ap, bp, w, ab))

# a <= b  ->  n*a <= n*b
law mul_r:
  for +n: Nat
  for +a: Nat
  for +b: Nat
  for +ab: Le(a, b)
  Le(Nat.mul(n, a), Nat.mul(n, b))

def mul_r(n, a, b, ab):
  match n:
    case 0n:
      {==}
    case 1n+p:
      add(a, b, Nat.mul(p, a), Nat.mul(p, b), ab, mul_r(p, a, b, ab))
