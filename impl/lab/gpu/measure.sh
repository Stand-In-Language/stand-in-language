#!/usr/bin/env bash
# measure.sh: the numbers of MEASURED.md sections 1, 3 and 5 (best of N).
cd "$(dirname "$0")/../.."
B=./bin/bench
best() {  # best ms of n runs of: bench args...
  local n=$1; shift; local b=""
  for i in $(seq 1 $n); do
    local ms=$($B "$@" 2>&1 | sed -n 's/^ms \([0-9]*\) show.*/\1/p')
    if [ -z "$b" ] || [ "$ms" -lt "$b" ]; then b=$ms; fi
  done
  echo "$b"
}
echo "== section 1 (one core)"
for a in "up 20 0" "up 22 0" "down 22 1000000" "dup 16 0" "add 22 2000000" "pong 22 100"; do
  echo "$a: bound [$($B bound $a)] one $(best 3 one $a) ms"
done
echo "== section 5 (spin: many vs cl)"
for km in "10 12" "10 16" "12 10" "12 12" "12 14" "12 16" "13 12" "14 10" "14 12" "14 14" "16 8" "16 10" "16 12"; do
  echo "spin $km: one $( [ "${km% *}" -le 12 ] && best 1 one spin $km || echo -) many $(best 3 many spin $km) cl $(best 3 cl spin $km)"
done
for a in "map 10 12" "map 12 12" "map 14 6" "dup 12 12" "lazy 12 12" "up 22 0"; do
  echo "$a: many $(best 3 many $a) cl $(best 3 cl $a)"
done
echo "== the command (whole process, s)"
for fx in "examples/pingpong.tel 20" "lab/gpu/cmd/wide.tel 20000"; do
  f=${fx% *}; x=${fx#* }
  for c in one many gpu; do
    s=$( { TIMEFORMAT=%R; time (echo $x | ./bin/telomare $c $f > /dev/null); } 2>&1 )
    echo "$f $x $c: $s s"
  done
done
