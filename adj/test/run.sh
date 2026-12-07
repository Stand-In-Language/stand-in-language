#!/usr/bin/env bash
# The measured squares, all at once on every core.
#
#   MASTER=.../bin/telomare BEND=.../bin/telomare adj/test/run.sh [RUN [COUNT [SIZED]]]
#
# 1. back: F reads back only what G wrote (back.bend), on 5000 changed terms.
# 2. surface: COUNT (default 300) random floor functions, each at a random
#    datum, written in regular Telomare's syntax (Surface.bend) as a
#    program that shows 1 where it answers what the floor says. Each is
#    run by master --fast, by the bend branch --fast, and by closer (which
#    reads it back to the floor: F after G, at the surface); the first
#    SIZED (default 40) also by master and the bend branch as they ship
#    (sized), 3 at a time, 120 s each at the most.
# The logic is in Bend; this builds, splits, runs and counts.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"; root="$(cd "$here/../.." && pwd)"
bend="${BENDC:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
closer="${CLOSER:-$root/closer/bin/telomare-closer}"
: "${MASTER:?path to master's telomare}" "${BEND:?path to the bend branch's telomare}"
run="${1:-1}"; count="${2:-300}"; sized="${3:-40}"
mkdir -p "$here/bin"
( "$bend" "$here/cases.bend" -o "$here/bin/cases" > "$here/bin/cases.log" 2>&1 & "$bend" "$here/back.bend" -o "$here/bin/back" > "$here/bin/back.log" 2>&1 & wait )
[ -x "$here/bin/cases" ] && [ -x "$here/bin/back" ] || { echo "the test programs did not build"; exit 1; }
echo "back: $("$here/bin/back" "$run" 5000)"
out="$(mktemp -d)"
"$here/bin/cases" "$run" "$count" 3 | awk -v d="$out" '/^## case /{f=d"/c"$3".tel"; next} /^## skip /{skip++; f=""; next} f{print > f} END{print skip+0 > d"/skipped"}'
n=$(ls "$out"/c*.tel 2>/dev/null | wc -l)
one() { # engine case
  e="$1"; c="$2"; d="$out/$e.$c"; mkdir -p "$d"; cp "$out/$c.tel" "$d/"; cd "$d"
  case "$e" in
    master-fast) cmd=("$MASTER" "$c.tel" --fast) ;;
    bend-fast)   cmd=("$BEND" "$c.tel" --fast) ;;
    closer)      cmd=("$closer" one "$c.tel") ;;
    master)      cmd=("$MASTER" "$c.tel") ;;
    bend)        cmd=("$BEND" "$c.tel") ;;
  esac
  timeout "${TIMEOUT:-120}" "${cmd[@]}" < /dev/null > stdout 2> stderr; echo $? > rc
}
export -f one; export out MASTER BEND closer
ls "$out" | sed -n 's/^\(c[0-9]*\)\.tel$/\1/p' | sort -V > "$out/list"
for e in master-fast bend-fast closer; do sed "s/^/$e /" "$out/list"; done | xargs -P "$(nproc)" -n 2 bash -c 'one "$@"' _
for e in master bend; do head -n "$sized" "$out/list" | sed "s/^/$e /"; done | xargs -P 3 -n 2 bash -c 'one "$@"' _
echo "surface: $n cases ($(cat "$out/skipped") left out: answer or function too big)"
for e in master-fast bend-fast closer master bend; do
  yes=0; no=0; other=0; tot=0
  for d in "$out/$e".c*; do [ -d "$d" ] || continue; tot=$((tot+1))
    if [ "$(cat "$d/stdout")" = 1 ]; then yes=$((yes+1)); elif [ "$(cat "$d/stdout")" = 0 ]; then no=$((no+1)); echo "  $e $(basename "$d"): answers 0"; else other=$((other+1)); fi
  done
  echo "  $e: $yes of $tot show 1 (the floor's answer); $no show 0; $other neither (refused, or out of time)"
done
[ -n "${KEEP:-}" ] && echo "kept in $out" || rm -rf "$out"
