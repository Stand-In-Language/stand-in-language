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

# How big an answer is
# --------------------

# o is a's answer on d, z the size of b's on o: then z is inside lseq.
law chain:
  for +m1: T.Mask
  for +g1: Nat
  for +m2: T.Mask
  for +g2: Nat
  for +d: S.D
  for +o: S.D
  for +z: Nat
  for h1: O.Le(S.size(o), Nat.add(msize(m1, d), g1))
  for h2: O.Le(z, Nat.add(msize(m2, o), g2))
  O.Le(z, Nat.add(msize(T.mscale(T.maxw(m2), m1), d),
    Nat.add(Nat.mul(g1, T.maxw(m2)), g2)))

def chain(m1, g1, m2, g2, d, o, z, h1, h2):
  O.trans(z, Nat.add(msize(m2, o), g2),
    Nat.add(msize(T.mscale(T.maxw(m2), m1), d),
      Nat.add(Nat.mul(g1, T.maxw(m2)), g2)),
    h2,
    O.trans(Nat.add(msize(m2, o), g2),
      Nat.add(Nat.mul(S.size(o), T.maxw(m2)), g2),
      Nat.add(msize(T.mscale(T.maxw(m2), m1), d),
        Nat.add(Nat.mul(g1, T.maxw(m2)), g2)),
      O.add_m(msize(m2, o), Nat.mul(S.size(o), T.maxw(m2)), g2,
        msize_le(m2, o)),
      O.trans(Nat.add(Nat.mul(S.size(o), T.maxw(m2)), g2),
        Nat.add(Nat.mul(Nat.add(msize(m1, d), g1), T.maxw(m2)), g2),
        Nat.add(msize(T.mscale(T.maxw(m2), m1), d),
          Nat.add(Nat.mul(g1, T.maxw(m2)), g2)),
        O.add_m(Nat.mul(S.size(o), T.maxw(m2)),
          Nat.mul(Nat.add(msize(m1, d), g1), T.maxw(m2)), g2,
          O.mul_l(S.size(o), Nat.add(msize(m1, d), g1), T.maxw(m2), h1)),
        O.trans(Nat.add(Nat.mul(Nat.add(msize(m1, d), g1), T.maxw(m2)), g2),
          Nat.add(Nat.add(Nat.mul(msize(m1, d), T.maxw(m2)),
            Nat.mul(g1, T.maxw(m2))), g2),
          Nat.add(msize(T.mscale(T.maxw(m2), m1), d),
            Nat.add(Nat.mul(g1, T.maxw(m2)), g2)),
          O.add_m(Nat.mul(Nat.add(msize(m1, d), g1), T.maxw(m2)),
            Nat.add(Nat.mul(msize(m1, d), T.maxw(m2)), Nat.mul(g1, T.maxw(m2))),
            g2, O.dist_ge(msize(m1, d), g1, T.maxw(m2))),
          O.trans(Nat.add(Nat.add(Nat.mul(msize(m1, d), T.maxw(m2)),
              Nat.mul(g1, T.maxw(m2))), g2),
            Nat.add(Nat.add(msize(T.mscale(T.maxw(m2), m1), d),
              Nat.mul(g1, T.maxw(m2))), g2),
            Nat.add(msize(T.mscale(T.maxw(m2), m1), d),
              Nat.add(Nat.mul(g1, T.maxw(m2)), g2)),
            O.add_m(Nat.add(Nat.mul(msize(m1, d), T.maxw(m2)),
                Nat.mul(g1, T.maxw(m2))),
              Nat.add(msize(T.mscale(T.maxw(m2), m1), d),
                Nat.mul(g1, T.maxw(m2))),
              g2,
              O.add_m(Nat.mul(msize(m1, d), T.maxw(m2)),
                msize(T.mscale(T.maxw(m2), m1), d),
                Nat.mul(g1, T.maxw(m2)),
                mscale_ok(T.maxw(m2), m1, d))),
            O.assoc_l(msize(T.mscale(T.maxw(m2), m1), d),
              Nat.mul(g1, T.maxw(m2)), g2))))))

# q after p, through lseq.
law gen:
  for +p: T.Program
  for +q: T.Program
  for +d: S.D
  for hp: O.Le(S.size(S.out(T.run.go(p, d, S.Atom{}))),
    Nat.add(msize(T.lmask(T.lin(p)), d), T.lgain(T.lin(p))))
  for hq: O.Le(S.size(S.out(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
    Nat.add(msize(T.lmask(T.lin(q)), S.out(T.run.go(p, d, S.Atom{}))),
      T.lgain(T.lin(q))))
  O.Le(S.size(S.out(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
    Nat.add(msize(T.lmask(T.lseq(T.lin(p), T.lin(q))), d),
      T.lgain(T.lseq(T.lin(p), T.lin(q)))))

def gen(p, q, d, hp, hq):
  chain(T.lmask(T.lin(p)), T.lgain(T.lin(p)), T.lmask(T.lin(q)),
    T.lgain(T.lin(q)), d, S.out(T.run.go(p, d, S.Atom{})),
    S.size(S.out(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
    hp, hq)

# q after p, through lthen.
law thn:
  for +p: T.Program
  for +q: T.Program
  for +d: S.D
  for hp: O.Le(S.size(S.out(T.run.go(p, d, S.Atom{}))),
    Nat.add(msize(T.lmask(T.lin(p)), d), T.lgain(T.lin(p))))
  for hq: O.Le(S.size(S.out(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
    Nat.add(msize(T.lmask(T.lin(q)), S.out(T.run.go(p, d, S.Atom{}))),
      T.lgain(T.lin(q))))
  O.Le(S.size(S.out(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))),
    Nat.add(msize(T.lmask(T.lthen(p, T.lin(p), T.lin(q))), d),
      T.lgain(T.lthen(p, T.lin(p), T.lin(q)))))

def thn(p, q, d, hp, hq):
  match p:
    case T.Same{}:
      hq
    case T.Drop{}:
      gen(T.Drop{}, q, d, hp, hq)
    case T.Both{x, y}:
      gen(T.Both{x, y}, q, d, hp, hq)
    case T.Left{}:
      O.trans(S.size(S.out(T.run.go(q, S.left(d), S.Atom{}))),
        Nat.add(msize(T.lmask(T.lin(q)), S.left(d)), T.lgain(T.lin(q))),
        Nat.add(msize(T.MN{0n, T.lmask(T.lin(q)), T.W{0n}}, d), T.lgain(T.lin(q))),
        hq,
        O.add_m(msize(T.lmask(T.lin(q)), S.left(d)),
          msize(T.MN{0n, T.lmask(T.lin(q)), T.W{0n}}, d), T.lgain(T.lin(q)),
          nest_l(T.lmask(T.lin(q)), d)))
    case T.Right{}:
      O.trans(S.size(S.out(T.run.go(q, S.right(d), S.Atom{}))),
        Nat.add(msize(T.lmask(T.lin(q)), S.right(d)), T.lgain(T.lin(q))),
        Nat.add(msize(T.MN{0n, T.W{0n}, T.lmask(T.lin(q))}, d), T.lgain(T.lin(q))),
        hq,
        O.add_m(msize(T.lmask(T.lin(q)), S.right(d)),
          msize(T.MN{0n, T.W{0n}, T.lmask(T.lin(q))}, d), T.lgain(T.lin(q)),
          nest_r(T.lmask(T.lin(q)), d)))
    case T.Then{x, y}:
      gen(T.Then{x, y}, q, d, hp, hq)
    case T.If{x, y}:
      gen(T.If{x, y}, q, d, hp, hq)
    case T.Br{x, y}:
      gen(T.Br{x, y}, q, d, hp, hq)
    case T.Twice{x}:
      gen(T.Twice{x}, q, d, hp, hq)

# The answer has no more cells than lin says.
law lin_ok:
  for +f: T.Program
  for +d: S.D
  for +c: S.D
  O.Le(S.size(S.out(T.run.go(f, d, c))),
    Nat.add(msize(T.lmask(T.lin(f)), d), T.lgain(T.lin(f))))

def lin_ok(f, d, c):
  match f:
    case T.Same{}:
      O.trans(S.size(d), msize(T.W{1n}, d), Nat.add(msize(T.W{1n}, d), 0n),
        w1(d), O.add_z2(msize(T.W{1n}, d)))
    case T.Drop{}:
      O.zero(Nat.add(msize(T.W{0n}, d), 0n))
    case T.Both{p, q}:
      O.trans(
        1n+Nat.add(S.size(S.out(T.run.go(p, d, S.Atom{}))),
          S.size(S.out(T.run.go(q, d, S.Atom{})))),
        1n+Nat.add(msize(T.madd(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
          Nat.add(T.lgain(T.lin(p)), T.lgain(T.lin(q)))),
        Nat.add(msize(T.madd(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
          1n+Nat.add(T.lgain(T.lin(p)), T.lgain(T.lin(q)))),
        O.trans(
          Nat.add(S.size(S.out(T.run.go(p, d, S.Atom{}))),
            S.size(S.out(T.run.go(q, d, S.Atom{})))),
          Nat.add(Nat.add(msize(T.lmask(T.lin(p)), d), T.lgain(T.lin(p))),
            Nat.add(msize(T.lmask(T.lin(q)), d), T.lgain(T.lin(q)))),
          Nat.add(msize(T.madd(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
            Nat.add(T.lgain(T.lin(p)), T.lgain(T.lin(q)))),
          O.add(S.size(S.out(T.run.go(p, d, S.Atom{}))),
            Nat.add(msize(T.lmask(T.lin(p)), d), T.lgain(T.lin(p))),
            S.size(S.out(T.run.go(q, d, S.Atom{}))),
            Nat.add(msize(T.lmask(T.lin(q)), d), T.lgain(T.lin(q))),
            lin_ok(p, d, S.Atom{}), lin_ok(q, d, S.Atom{})),
          O.trans(
            Nat.add(Nat.add(msize(T.lmask(T.lin(p)), d), T.lgain(T.lin(p))),
              Nat.add(msize(T.lmask(T.lin(q)), d), T.lgain(T.lin(q)))),
            Nat.add(Nat.add(msize(T.lmask(T.lin(p)), d), msize(T.lmask(T.lin(q)), d)),
              Nat.add(T.lgain(T.lin(p)), T.lgain(T.lin(q)))),
            Nat.add(msize(T.madd(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
              Nat.add(T.lgain(T.lin(p)), T.lgain(T.lin(q)))),
            O.swap4(msize(T.lmask(T.lin(p)), d), T.lgain(T.lin(p)),
              msize(T.lmask(T.lin(q)), d), T.lgain(T.lin(q))),
            O.add_m(Nat.add(msize(T.lmask(T.lin(p)), d), msize(T.lmask(T.lin(q)), d)),
              msize(T.madd(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
              Nat.add(T.lgain(T.lin(p)), T.lgain(T.lin(q))),
              madd_ok(T.lmask(T.lin(p)), T.lmask(T.lin(q)), d)))),
        O.succ_r(msize(T.madd(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
          Nat.add(T.lgain(T.lin(p)), T.lgain(T.lin(q)))))
    case T.Left{}:
      match d:
        case S.Atom{}:
          {==}
        case S.Pair{a, b}:
          O.trans(S.size(a), msize(T.W{1n}, a),
            Nat.add(Nat.add(msize(T.W{1n}, a), msize(T.W{0n}, b)), 0n),
            w1(a),
            O.trans(msize(T.W{1n}, a),
              Nat.add(msize(T.W{1n}, a), msize(T.W{0n}, b)),
              Nat.add(Nat.add(msize(T.W{1n}, a), msize(T.W{0n}, b)), 0n),
              O.add_r(msize(T.W{1n}, a), msize(T.W{0n}, b)),
              O.add_z2(Nat.add(msize(T.W{1n}, a), msize(T.W{0n}, b)))))
    case T.Right{}:
      match d:
        case S.Atom{}:
          {==}
        case S.Pair{a, b}:
          O.trans(S.size(b), msize(T.W{1n}, b),
            Nat.add(Nat.add(msize(T.W{0n}, a), msize(T.W{1n}, b)), 0n),
            w1(b),
            O.trans(msize(T.W{1n}, b),
              Nat.add(msize(T.W{0n}, a), msize(T.W{1n}, b)),
              Nat.add(Nat.add(msize(T.W{0n}, a), msize(T.W{1n}, b)), 0n),
              O.add_l(msize(T.W{0n}, a), msize(T.W{1n}, b)),
              O.add_z2(Nat.add(msize(T.W{0n}, a), msize(T.W{1n}, b)))))
    case T.Then{p, q}:
      thn(p, q, d, lin_ok(p, d, S.Atom{}),
        lin_ok(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))
    case T.If{t, b}:
      lin_ok(b, d, S.out(T.run.go(t, d, S.Atom{})))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          O.trans(S.size(S.out(T.run.go(q, d, S.Atom{}))),
            Nat.add(msize(T.lmask(T.lin(q)), d), T.lgain(T.lin(q))),
            Nat.add(msize(T.mmax(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
              Nat.max(T.lgain(T.lin(p)), T.lgain(T.lin(q)))),
            lin_ok(q, d, S.Atom{}),
            O.add(msize(T.lmask(T.lin(q)), d),
              msize(T.mmax(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
              T.lgain(T.lin(q)), Nat.max(T.lgain(T.lin(p)), T.lgain(T.lin(q))),
              mmax_r(T.lmask(T.lin(p)), T.lmask(T.lin(q)), d),
              O.max_r(T.lgain(T.lin(p)), T.lgain(T.lin(q)))))
        case S.Pair{x, y}:
          O.trans(S.size(S.out(T.run.go(p, d, S.Atom{}))),
            Nat.add(msize(T.lmask(T.lin(p)), d), T.lgain(T.lin(p))),
            Nat.add(msize(T.mmax(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
              Nat.max(T.lgain(T.lin(p)), T.lgain(T.lin(q)))),
            lin_ok(p, d, S.Atom{}),
            O.add(msize(T.lmask(T.lin(p)), d),
              msize(T.mmax(T.lmask(T.lin(p)), T.lmask(T.lin(q))), d),
              T.lgain(T.lin(p)), Nat.max(T.lgain(T.lin(p)), T.lgain(T.lin(q))),
              mmax_l(T.lmask(T.lin(p)), T.lmask(T.lin(q)), d),
              O.max_l(T.lgain(T.lin(p)), T.lgain(T.lin(q)))))
    case T.Twice{p}:
      gen(p, p, d, lin_ok(p, d, S.Atom{}),
        lin_ok(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))

# The bounds grow with the input
# ------------------------------

law grow_mono:
  for +f: T.Program
  for +n: Nat
  for +m: Nat
  for +h: O.Le(n, m)
  O.Le(T.grow(f, n), T.grow(f, m))

def grow_mono(f, n, m, h):
  O.add_m(Nat.mul(n, T.maxw(T.lmask(T.lin(f)))),
    Nat.mul(m, T.maxw(T.lmask(T.lin(f)))), T.lgain(T.lin(f)),
    O.mul_l(n, m, T.maxw(T.lmask(T.lin(f))), h))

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
      cells_mono(p, Nat.max(n, T.grow(p, n)), Nat.max(m, T.grow(p, m)),
        O.max(n, m, T.grow(p, n), T.grow(p, m), h, grow_mono(p, n, m, h)))

# The run is inside its bounds
# ----------------------------

# The answer has no more cells than grow says.
law out_grow:
  for +f: T.Program
  for +d: S.D
  for +c: S.D
  O.Le(S.size(S.out(T.run.go(f, d, c))), T.grow(f, S.size(d)))

def out_grow(f, d, c):
  O.trans(S.size(S.out(T.run.go(f, d, c))),
    Nat.add(msize(T.lmask(T.lin(f)), d), T.lgain(T.lin(f))),
    T.grow(f, S.size(d)),
    lin_ok(f, d, c),
    O.add_m(msize(T.lmask(T.lin(f)), d),
      Nat.mul(S.size(d), T.maxw(T.lmask(T.lin(f)))), T.lgain(T.lin(f)),
      msize_le(T.lmask(T.lin(f)), d)))

# No more steps than steps says.
law time_ok:
  for +f: T.Program
  for +d: S.D
  for +c: S.D
  O.Le(S.time(T.run.go(f, d, c)), T.steps(f))

def time_ok(f, d, c):
  match f:
    case T.Same{}:
      {==}
    case T.Drop{}:
      {==}
    case T.Both{p, q}:
      O.add(S.time(T.run.go(p, d, S.Atom{})), T.steps(p),
        S.time(T.run.go(q, d, S.Atom{})), T.steps(q),
        time_ok(p, d, S.Atom{}), time_ok(q, d, S.Atom{}))
    case T.Left{}:
      {==}
    case T.Right{}:
      {==}
    case T.Then{p, q}:
      O.add(S.time(T.run.go(p, d, S.Atom{})), T.steps(p),
        S.time(T.run.go(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        T.steps(q),
        time_ok(p, d, S.Atom{}),
        time_ok(q, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))
    case T.If{t, b}:
      O.add(S.time(T.run.go(t, d, S.Atom{})), T.steps(t),
        S.time(T.run.go(b, d, S.out(T.run.go(t, d, S.Atom{})))),
        T.steps(b),
        time_ok(t, d, S.Atom{}),
        time_ok(b, d, S.out(T.run.go(t, d, S.Atom{}))))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          O.trans(S.time(T.run.go(q, d, S.Atom{})), T.steps(q),
            Nat.max(T.steps(p), T.steps(q)),
            time_ok(q, d, S.Atom{}),
            O.max_r(T.steps(p), T.steps(q)))
        case S.Pair{x, y}:
          O.trans(S.time(T.run.go(p, d, S.Atom{})), T.steps(p),
            Nat.max(T.steps(p), T.steps(q)),
            time_ok(p, d, S.Atom{}),
            O.max_l(T.steps(p), T.steps(q)))
    case T.Twice{p}:
      O.add(S.time(T.run.go(p, d, S.Atom{})), T.steps(p),
        S.time(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        T.steps(p),
        time_ok(p, d, S.Atom{}),
        time_ok(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}))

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
      O.max_in(S.space(T.run.go(p, d, S.Atom{})),
        S.space(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
        T.cells(p, Nat.max(S.size(d), T.grow(p, S.size(d)))),
        O.trans(S.space(T.run.go(p, d, S.Atom{})), T.cells(p, S.size(d)),
          T.cells(p, Nat.max(S.size(d), T.grow(p, S.size(d)))),
          space_ok(p, d, S.Atom{}),
          cells_mono(p, S.size(d), Nat.max(S.size(d), T.grow(p, S.size(d))),
            O.max_l(S.size(d), T.grow(p, S.size(d))))),
        O.trans(S.space(T.run.go(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{})),
          T.cells(p, S.size(S.out(T.run.go(p, d, S.Atom{})))),
          T.cells(p, Nat.max(S.size(d), T.grow(p, S.size(d)))),
          space_ok(p, S.out(T.run.go(p, d, S.Atom{})), S.Atom{}),
          cells_mono(p, S.size(S.out(T.run.go(p, d, S.Atom{}))),
            Nat.max(S.size(d), T.grow(p, S.size(d))),
            O.trans(S.size(S.out(T.run.go(p, d, S.Atom{}))),
              T.grow(p, S.size(d)),
              Nat.max(S.size(d), T.grow(p, S.size(d))),
              out_grow(p, d, S.Atom{}),
              O.max_r(S.size(d), T.grow(p, S.size(d)))))))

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
# touch
