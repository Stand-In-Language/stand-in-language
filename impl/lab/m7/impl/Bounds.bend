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

# Masks
# -----

# The cells of d that a mask counts (T.Mask, in Telomare.bend).
def msize(m: T.Mask, d: S.D) -> Nat:
  match m d:
    case T.W{k} S.Atom{}:
      0n
    case T.W{+k} S.Pair{a, b}:
      Nat.add(k, Nat.add(msize(T.W{k}, a), msize(T.W{k}, b)))
    case T.MN{k, l, r} S.Atom{}:
      0n
    case T.MN{k, l, r} S.Pair{a, b}:
      Nat.add(k, Nat.add(msize(l, a), msize(r, b)))

# Reading all of d once counts all its cells.
law w1:
  for +d: S.D
  O.Le(S.size(d), msize(T.W{1n}, d))

def w1(d):
  match d:
    case S.Atom{}:
      {==}
    case S.Pair{a, b}:
      O.add(S.size(a), msize(T.W{1n}, a), S.size(b), msize(T.W{1n}, b),
        w1(a), w1(b))

# The atom has no cells to count.
law matom:
  for +m: T.Mask
  O.Le(msize(m, S.Atom{}), 0n)

def matom(m):
  match m:
    case T.W{k}:
      {==}
    case T.MN{k, l, r}:
      {==}

# x <= y, a <= e, b <= f  ->  x + (a + b) <= y + (e + f)
law pat2:
  for +x: Nat
  for +y: Nat
  for +a: Nat
  for +b: Nat
  for +e: Nat
  for +f: Nat
  for xy: O.Le(x, y)
  for ae: O.Le(a, e)
  for bf: O.Le(b, f)
  O.Le(Nat.add(x, Nat.add(a, b)), Nat.add(y, Nat.add(e, f)))

def pat2(x, y, a, b, e, f, xy, ae, bf):
  O.add(x, y, Nat.add(a, b), Nat.add(e, f), xy, O.add(a, e, b, f, ae, bf))

# a + c <= e, b + d <= f  ->  (x + (a + b)) + (y + (c + d)) <= (x + y) + (e + f)
law pat4:
  for +x: Nat
  for +y: Nat
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for +e: Nat
  for +f: Nat
  for ace: O.Le(Nat.add(a, c), e)
  for bdf: O.Le(Nat.add(b, d), f)
  O.Le(Nat.add(Nat.add(x, Nat.add(a, b)), Nat.add(y, Nat.add(c, d))),
    Nat.add(Nat.add(x, y), Nat.add(e, f)))

def pat4(x, y, a, b, c, d, e, f, ace, bdf):
  O.trans(Nat.add(Nat.add(x, Nat.add(a, b)), Nat.add(y, Nat.add(c, d))),
    Nat.add(Nat.add(x, y), Nat.add(Nat.add(a, b), Nat.add(c, d))),
    Nat.add(Nat.add(x, y), Nat.add(e, f)),
    O.swap4(x, Nat.add(a, b), y, Nat.add(c, d)),
    O.add_k(Nat.add(x, y), Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(e, f),
      O.trans(Nat.add(Nat.add(a, b), Nat.add(c, d)),
        Nat.add(Nat.add(a, c), Nat.add(b, d)),
        Nat.add(e, f),
        O.swap4(a, b, c, d),
        O.add(Nat.add(a, c), e, Nat.add(b, d), f, ace, bdf))))

# a*w <= e, b*w <= f  ->  (k + (a + b))*w <= k*w + (e + f)
law scl:
  for +k: Nat
  for +a: Nat
  for +b: Nat
  for +w: Nat
  for +e: Nat
  for +f: Nat
  for ae: O.Le(Nat.mul(a, w), e)
  for bf: O.Le(Nat.mul(b, w), f)
  O.Le(Nat.mul(Nat.add(k, Nat.add(a, b)), w), Nat.add(Nat.mul(k, w), Nat.add(e, f)))

def scl(k, a, b, w, e, f, ae, bf):
  O.trans(Nat.mul(Nat.add(k, Nat.add(a, b)), w),
    Nat.add(Nat.mul(k, w), Nat.mul(Nat.add(a, b), w)),
    Nat.add(Nat.mul(k, w), Nat.add(e, f)),
    O.dist_ge(k, Nat.add(a, b), w),
    O.add_k(Nat.mul(k, w), Nat.mul(Nat.add(a, b), w), Nat.add(e, f),
      O.trans(Nat.mul(Nat.add(a, b), w),
        Nat.add(Nat.mul(a, w), Nat.mul(b, w)),
        Nat.add(e, f),
        O.dist_ge(a, b, w),
        O.add(Nat.mul(a, w), e, Nat.mul(b, w), f, ae, bf))))

# Two masks read, the sum counts what each counts.
law madd_ok:
  for +a: T.Mask
  for +b: T.Mask
  for +d: S.D
  O.Le(Nat.add(msize(a, d), msize(b, d)), msize(T.madd(a, b), d))

def madd_ok(a, b, d):
  match a b d:
    case T.W{x} T.W{y} S.Atom{}:
      {==}
    case T.W{x} T.W{y} S.Pair{u, v}:
      pat4(x, y, msize(T.W{x}, u), msize(T.W{x}, v),
        msize(T.W{y}, u), msize(T.W{y}, v),
        msize(T.W{Nat.add(x, y)}, u), msize(T.W{Nat.add(x, y)}, v),
        madd_ok(T.W{x}, T.W{y}, u), madd_ok(T.W{x}, T.W{y}, v))
    case T.W{x} T.MN{k, l, r} S.Atom{}:
      {==}
    case T.W{x} T.MN{k, l, r} S.Pair{u, v}:
      pat4(x, k, msize(T.W{x}, u), msize(T.W{x}, v), msize(l, u), msize(r, v),
        msize(T.madd(T.W{x}, l), u), msize(T.madd(T.W{x}, r), v),
        madd_ok(T.W{x}, l, u), madd_ok(T.W{x}, r, v))
    case T.MN{k, l, r} T.W{y} S.Atom{}:
      {==}
    case T.MN{k, l, r} T.W{y} S.Pair{u, v}:
      pat4(k, y, msize(l, u), msize(r, v), msize(T.W{y}, u), msize(T.W{y}, v),
        msize(T.madd(l, T.W{y}), u), msize(T.madd(r, T.W{y}), v),
        madd_ok(l, T.W{y}, u), madd_ok(r, T.W{y}, v))
    case T.MN{k, l, r} T.MN{j, s, t} S.Atom{}:
      {==}
    case T.MN{k, l, r} T.MN{j, s, t} S.Pair{u, v}:
      pat4(k, j, msize(l, u), msize(r, v), msize(s, u), msize(t, v),
        msize(T.madd(l, s), u), msize(T.madd(r, t), v),
        madd_ok(l, s, u), madd_ok(r, t, v))

# One or the other read: the larger count counts more than either.
law mmax_l:
  for +a: T.Mask
  for +b: T.Mask
  for +d: S.D
  O.Le(msize(a, d), msize(T.mmax(a, b), d))

def mmax_l(a, b, d):
  match a b d:
    case T.W{x} T.W{y} S.Atom{}:
      {==}
    case T.W{x} T.W{y} S.Pair{u, v}:
      pat2(x, Nat.max(x, y), msize(T.W{x}, u), msize(T.W{x}, v),
        msize(T.W{Nat.max(x, y)}, u), msize(T.W{Nat.max(x, y)}, v),
        O.max_l(x, y), mmax_l(T.W{x}, T.W{y}, u), mmax_l(T.W{x}, T.W{y}, v))
    case T.W{x} T.MN{k, l, r} S.Atom{}:
      {==}
    case T.W{x} T.MN{k, l, r} S.Pair{u, v}:
      pat2(x, Nat.max(x, k), msize(T.W{x}, u), msize(T.W{x}, v),
        msize(T.mmax(T.W{x}, l), u), msize(T.mmax(T.W{x}, r), v),
        O.max_l(x, k), mmax_l(T.W{x}, l, u), mmax_l(T.W{x}, r, v))
    case T.MN{k, l, r} T.W{y} S.Atom{}:
      {==}
    case T.MN{k, l, r} T.W{y} S.Pair{u, v}:
      pat2(k, Nat.max(k, y), msize(l, u), msize(r, v),
        msize(T.mmax(l, T.W{y}), u), msize(T.mmax(r, T.W{y}), v),
        O.max_l(k, y), mmax_l(l, T.W{y}, u), mmax_l(r, T.W{y}, v))
    case T.MN{k, l, r} T.MN{j, s, t} S.Atom{}:
      {==}
    case T.MN{k, l, r} T.MN{j, s, t} S.Pair{u, v}:
      pat2(k, Nat.max(k, j), msize(l, u), msize(r, v),
        msize(T.mmax(l, s), u), msize(T.mmax(r, t), v),
        O.max_l(k, j), mmax_l(l, s, u), mmax_l(r, t, v))

law mmax_r:
  for +a: T.Mask
  for +b: T.Mask
  for +d: S.D
  O.Le(msize(b, d), msize(T.mmax(a, b), d))

def mmax_r(a, b, d):
  match a b d:
    case T.W{x} T.W{y} S.Atom{}:
      {==}
    case T.W{x} T.W{y} S.Pair{u, v}:
      pat2(y, Nat.max(x, y), msize(T.W{y}, u), msize(T.W{y}, v),
        msize(T.W{Nat.max(x, y)}, u), msize(T.W{Nat.max(x, y)}, v),
        O.max_r(x, y), mmax_r(T.W{x}, T.W{y}, u), mmax_r(T.W{x}, T.W{y}, v))
    case T.W{x} T.MN{k, l, r} S.Atom{}:
      {==}
    case T.W{x} T.MN{k, l, r} S.Pair{u, v}:
      pat2(k, Nat.max(x, k), msize(l, u), msize(r, v),
        msize(T.mmax(T.W{x}, l), u), msize(T.mmax(T.W{x}, r), v),
        O.max_r(x, k), mmax_r(T.W{x}, l, u), mmax_r(T.W{x}, r, v))
    case T.MN{k, l, r} T.W{y} S.Atom{}:
      {==}
    case T.MN{k, l, r} T.W{y} S.Pair{u, v}:
      pat2(y, Nat.max(k, y), msize(T.W{y}, u), msize(T.W{y}, v),
        msize(T.mmax(l, T.W{y}), u), msize(T.mmax(r, T.W{y}), v),
        O.max_r(k, y), mmax_r(l, T.W{y}, u), mmax_r(r, T.W{y}, v))
    case T.MN{k, l, r} T.MN{j, s, t} S.Atom{}:
      {==}
    case T.MN{k, l, r} T.MN{j, s, t} S.Pair{u, v}:
      pat2(j, Nat.max(k, j), msize(s, u), msize(t, v),
        msize(T.mmax(l, s), u), msize(T.mmax(r, t), v),
        O.max_r(k, j), mmax_r(l, s, u), mmax_r(r, t, v))

# Read w times over: w times the count.
law mscale_ok:
  for +w: Nat
  for +m: T.Mask
  for +d: S.D
  O.Le(Nat.mul(msize(m, d), w), msize(T.mscale(w, m), d))

def mscale_ok(w, m, d):
  match m d:
    case T.W{k} S.Atom{}:
      {==}
    case T.W{k} S.Pair{u, v}:
      scl(k, msize(T.W{k}, u), msize(T.W{k}, v), w,
        msize(T.W{Nat.mul(k, w)}, u), msize(T.W{Nat.mul(k, w)}, v),
        mscale_ok(w, T.W{k}, u), mscale_ok(w, T.W{k}, v))
    case T.MN{k, l, r} S.Atom{}:
      {==}
    case T.MN{k, l, r} S.Pair{u, v}:
      scl(k, msize(l, u), msize(r, v), w,
        msize(T.mscale(w, l), u), msize(T.mscale(w, r), v),
        mscale_ok(w, l, u), mscale_ok(w, r, v))

# A mask counts no more than its largest count times the size.
law msize_le:
  for +m: T.Mask
  for +d: S.D
  O.Le(msize(m, d), Nat.mul(S.size(d), T.maxw(m)))

def msize_le(m, d):
  match m d:
    case T.W{k} S.Atom{}:
      {==}
    case T.W{k} S.Pair{u, v}:
      O.add_k(k, Nat.add(msize(T.W{k}, u), msize(T.W{k}, v)),
        Nat.mul(Nat.add(S.size(u), S.size(v)), k),
        O.trans(Nat.add(msize(T.W{k}, u), msize(T.W{k}, v)),
          Nat.add(Nat.mul(S.size(u), k), Nat.mul(S.size(v), k)),
          Nat.mul(Nat.add(S.size(u), S.size(v)), k),
          O.add(msize(T.W{k}, u), Nat.mul(S.size(u), k),
            msize(T.W{k}, v), Nat.mul(S.size(v), k),
            msize_le(T.W{k}, u), msize_le(T.W{k}, v)),
          O.dist_le(S.size(u), S.size(v), k)))
    case T.MN{k, l, r} S.Atom{}:
      O.zero(0n)
    case T.MN{k, l, r} S.Pair{u, v}:
      O.add(k, Nat.max(k, Nat.max(T.maxw(l), T.maxw(r))),
        Nat.add(msize(l, u), msize(r, v)),
        Nat.mul(Nat.add(S.size(u), S.size(v)),
          Nat.max(k, Nat.max(T.maxw(l), T.maxw(r)))),
        O.max_l(k, Nat.max(T.maxw(l), T.maxw(r))),
        O.trans(Nat.add(msize(l, u), msize(r, v)),
          Nat.add(Nat.mul(S.size(u), Nat.max(k, Nat.max(T.maxw(l), T.maxw(r)))),
            Nat.mul(S.size(v), Nat.max(k, Nat.max(T.maxw(l), T.maxw(r))))),
          Nat.mul(Nat.add(S.size(u), S.size(v)),
            Nat.max(k, Nat.max(T.maxw(l), T.maxw(r)))),
          O.add(msize(l, u),
            Nat.mul(S.size(u), Nat.max(k, Nat.max(T.maxw(l), T.maxw(r)))),
            msize(r, v),
            Nat.mul(S.size(v), Nat.max(k, Nat.max(T.maxw(l), T.maxw(r)))),
            O.trans(msize(l, u), Nat.mul(S.size(u), T.maxw(l)),
              Nat.mul(S.size(u), Nat.max(k, Nat.max(T.maxw(l), T.maxw(r)))),
              msize_le(l, u),
              O.mul_r(S.size(u), T.maxw(l),
                Nat.max(k, Nat.max(T.maxw(l), T.maxw(r))),
                O.trans(T.maxw(l), Nat.max(T.maxw(l), T.maxw(r)),
                  Nat.max(k, Nat.max(T.maxw(l), T.maxw(r))),
                  O.max_l(T.maxw(l), T.maxw(r)),
                  O.max_r(k, Nat.max(T.maxw(l), T.maxw(r)))))),
            O.trans(msize(r, v), Nat.mul(S.size(v), T.maxw(r)),
              Nat.mul(S.size(v), Nat.max(k, Nat.max(T.maxw(l), T.maxw(r)))),
              msize_le(r, v),
              O.mul_r(S.size(v), T.maxw(r),
                Nat.max(k, Nat.max(T.maxw(l), T.maxw(r))),
                O.trans(T.maxw(r), Nat.max(T.maxw(l), T.maxw(r)),
                  Nat.max(k, Nat.max(T.maxw(l), T.maxw(r))),
                  O.max_r(T.maxw(l), T.maxw(r)),
                  O.max_r(k, Nat.max(T.maxw(l), T.maxw(r))))))),
          O.dist_le(S.size(u), S.size(v),
            Nat.max(k, Nat.max(T.maxw(l), T.maxw(r))))))

# A walk to the left, then m: m, put on the left.
law nest_l:
  for +m: T.Mask
  for +d: S.D
  O.Le(msize(m, S.left(d)), msize(T.MN{0n, m, T.W{0n}}, d))

def nest_l(m, d):
  match d:
    case S.Atom{}:
      matom(m)
    case S.Pair{a, b}:
      O.add_r(msize(m, a), msize(T.W{0n}, b))

law nest_r:
  for +m: T.Mask
  for +d: S.D
  O.Le(msize(m, S.right(d)), msize(T.MN{0n, T.W{0n}, m}, d))

def nest_r(m, d):
  match d:
    case S.Atom{}:
      matom(m)
    case S.Pair{a, b}:
      O.add_l(msize(T.W{0n}, a), msize(m, b))
