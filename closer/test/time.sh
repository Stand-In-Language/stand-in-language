#!/usr/bin/env bash
# time.sh [CASE...]: whole-process seconds of a case of cases.txt on each
# engine, one run at a time on an otherwise idle machine (diff.sh's own
# seconds are of runs made side by side). closer is the best of 5; the
# oracles are run once (their sized runs take minutes).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
closer="${CLOSER:-$here/../bin/telomare-closer}"
: "${MASTER:?path to master's telomare}" "${BEND:?path to the bend branch's telomare}"
cases=("$@"); [ ${#cases[@]} -eq 0 ] && cases=(simpleplus-34 ttt-win arith fact ratarith natarith)
d="$(mktemp -d)"; cp "$here"/tel/*.tel "$d/"; cd "$d"
run() { s=$(date +%s%N); printf '%b' "$input" | timeout "${TIMEOUT:-900}" "$@" > out 2> err; rc=$?; t=$(( ($(date +%s%N) - s) / 1000000 )); }
printf '%-16s %10s %12s %10s %12s %10s %s\n' case master master-fast bend bend-fast closer "(seconds; closer best of 5)"
for c in "${cases[@]}"; do
  IFS=$'\t' read -r name prog input < <(grep -P "^$c\t" "$here/cases.txt")
  run "$MASTER" "$prog"; m=$t; cp out want
  run "$MASTER" "$prog" --fast; mf=$t
  run "$BEND" "$prog"; b=$t
  run "$BEND" "$prog" --fast; bf=$t
  best=999999; for i in 1 2 3 4 5; do run "$closer" one "$prog"; [ "$t" -lt "$best" ] && best=$t; done
  cmp -s out want && ok=same || ok=DIFFERS
  f() { printf '%d.%03d' $(($1 / 1000)) $(($1 % 1000)); }
  printf '%-16s %10s %12s %10s %12s %10s %s\n' "$name" "$(f $m)" "$(f $mf)" "$(f $b)" "$(f $bf)" "$(f $best)" "$ok"
done
rm -rf "$d"
