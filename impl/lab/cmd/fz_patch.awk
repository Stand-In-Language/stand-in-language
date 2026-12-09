/^def gleaf\(\+s: U32\) -> GR2:/ { print "def gleaf(+s: U32) -> GR2:\n  gleaf_k(U32.to_nat((s % 5 : U32)), s)\n\ndef gleaf_k(c: Nat, +s: U32) -> GR2:\n  match c:"; skip=1; next }
skip==1 && /^    case 0n:/ { skip=0 }
skip==1 { next }
{ print }
