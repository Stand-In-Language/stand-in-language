#!/usr/bin/env bash
# fuzz.sh SEED COUNT: random programs through the command, on every chip,
# against the floor's answer; and every answer shown, read back.
cd "$(dirname "$0")"
T=../../bin/telomare
seed=${1:-1}; n=${2:-100}
mkdir -p fz
./fuzz "$seed" "$n" > fz/cases.txt
fail=0; ok=0
while IFS= read -r p && IFS= read -r i && IFS= read -r e; do
  p=${p#P }; i=${i#I }; e=${e#E }
  printf 'f = %s\nmain = if(same, (left f, 1), (0, 1))\n' "$p" > fz/prog.tel
  for chip in one many gpu; do
    got=$(printf '%s\n' "$i" | timeout 20 $T $chip fz/prog.tel 2>&1 | sed -n 2p)
    if [ "$got" != "$e" ]; then
      fail=$((fail+1)); echo "FAIL $chip: $p"; echo "  in:   $i"; echo "  want: $e"; echo "  got:  $got"
    else ok=$((ok+1)); fi
  done
  back=$(printf '%s\n' "$e" | timeout 20 $T fz/id.tel 2>&1 | sed -n 2p)
  [ "$back" = "$e" ] || { fail=$((fail+1)); echo "FAIL readback: $e -> $back"; }
done < fz/cases.txt
echo "ok $ok fail $fail"
