import Base

def big(k: Nat, +n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      big(p, Nat.add(n, n))

def main() -> IO(Unit):
  do IO<Unit>:
    t0 : Nat <- IO.now()
    +x : Nat = big(40n, 1n)
    IO.print(Nat.show(Nat.add(x, x)))
    IO.print(Nat.show(Nat.mul(x, 3n)))
    IO.print(Nat.show(Nat.mul(3n, x)))
    IO.print(Nat.show(Nat.max(x, 5n)))
    IO.print(Nat.show(Nat.sub(x, 1n)))
    IO.print(U32.show(U32.from_nat(Nat.sub(x, 1n))))
    t1 : Nat <- IO.now()
    IO.print(Nat.show(Nat.sub(t1, t0)))
