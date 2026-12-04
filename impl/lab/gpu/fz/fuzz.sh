#!/usr/bin/env bash
# fuzz.sh SEED COUNT: random programs (lab/cmd/fuzz) through telomare-all
# gpu (everything on the GPU: see mk.sh), against the floor's answer.
cd "$(dirname "$0")"
seed=${1:-1}; n=${2:-100}
mkdir -p cases
../../cmd/fuzz "$seed" "$n" > cases/cases-$seed.txt
fail=0; ok=0
while IFS= read -r p && IFS= read -r i && IFS= read -r e; do
  p=${p#P }; i=${i#I }; e=${e#E }
  printf 'f = %s\nmain = if(same, (left f, 1), (0, 1))\n' "$p" > cases/prog-$seed.tel
  got=$(printf '%s\n' "$i" | timeout 20 ./telomare-all gpu cases/prog-$seed.tel 2>&1 | sed -n 2p)
  if [ "$got" != "$e" ]; then
    fail=$((fail+1)); echo "FAIL: $p"; echo "  in:   $i"; echo "  want: $e"; echo "  got:  $got"
  else ok=$((ok+1)); fi
done < cases/cases-$seed.txt
echo "seed $seed: ok $ok fail $fail"
