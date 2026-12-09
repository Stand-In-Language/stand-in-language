import Base

def No(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def ft(e: {False{} == True{} : Bool}) -> Empty:
  %e : No(_)
  Unit{}

law le_zero:
  for b: Nat
  {Nat.is_le(0n, b) == True{} : Bool}

def le_zero(b):
  match b:
    case 0n:
      {==}
    case 1n+p:
      {==}

law le_refl:
  for a: Nat
  {Nat.is_le(a, a) == True{} : Bool}

def le_refl(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      le_refl(p)

law le_trans:
  for a: Nat
  for b: Nat
  for c: Nat
  for ab: {Nat.is_le(a, b) == True{} : Bool}
  for bc: {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(a, c) == True{} : Bool}

def le_trans(a, b, c, ab, bc):
  match a b c:
    case 0n _ x:
      le_zero(x)
    case 1n+ap 0n _:
      Empty.absurd({Nat.is_le(1n+ap, c) == True{} : Bool}, ft(ab))
    case 1n+ap 1n+bp 0n:
      Empty.absurd({Nat.is_le(1n+ap, 0n) == True{} : Bool}, ft(bc))
    case 1n+ap 1n+bp 1n+cp:
      le_trans(ap, bp, cp, ab, bc)
